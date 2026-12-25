import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import theorem.Dynamics.PolyIdentity

/-! # Kernel-checked polynomial identities with rational coefficients by reflection (foundation)

A polynomial identity `lhs = rhs` with rational coefficients, in any field of characteristic zero
and in any atoms, holds when the normal form of `lhs − rhs` is empty. The normal form is an integer
sparse polynomial of `theorem/Dynamics/PolyIdentity.lean` (`SPoly`) over a common natural
denominator; it is computed by the kernel (`decide +kernel`), with the arbitrary-precision
arithmetic of natural numbers (`Nat.gcd`, `Nat.div`, `Nat.mul`), and its soundness is proved once
(`qeq_of_check`). The tactic `qpoly_rfl` reifies the goal and runs the check; it closes the goals
that `ring` closes in a field when the denominators are numerals (`a / 32`, `(2 : α)⁻¹`,
`(1 / 480 : ℝ) * t`), and it is the normalization of `linear_combination (norm := qpoly_rfl) e`.

Scope.
* Generic: any field `α` of characteristic zero; expressions (`QExpr`): numerals, casts of
  numerals, variables, `+`, `−`, `·`, negation, powers with closed natural exponents, inverse
  and division; at most `1024` atoms (the codes of `PolyIdentity.primes`), identified up to
  reducible definitional equality as in `ring`. The reification takes an inverse or a quotient
  apart only when the inverted expression has no atom; when some inverted expression has atoms,
  the goal is first rewritten with `div_eq_mul_inv`, `mul_inv`, `inv_pow`, `inv_inv`, `inv_neg`
  (inverses of monomials, as `ring` reads them) and the remaining inverses are atoms. Exact
  identities only, no inequality.
* Data: a normal form (`QPoly`) is a pair (integer sparse polynomial `p`, denominator `d`) read as
  `p / d`. Sums are formed in balanced pairwise rounds, over the denominator `d / gcd(d, e) · e`;
  products multiply the denominators. The inverse of a constant `c / d` is `d c / |c|²`; the
  inverse of a nonconstant normal form is poisoned with the denominator `0`, which every
  operation keeps (`d · e`, `dᵏ` for `k ≥ 1`, `d / gcd(d, e) · e`); the check requires a nonzero
  final denominator, so a poisoned subexpression can only pass where its value does not matter.
* As in `PolyIdentity`, the operations are written with the recursors and every chain of
  reduction steps that produces no constructor passes through `PolyIdentity.tick`.
* Performance (measured, sanity information): in place of the closing `ring` of
  `ParametricResonance.ModalSixthExpandedShared1` (six identities of about 1100 monomials in about
  800 path words over `ℂ`) the module's `.olean` shrinks from 366 MB to 12 MB; for the
  `linear_combination` certificates of `ParametricResonance.TwoStatePicardSeventh` (rational
  coefficients, `sin² + cos² = 1`) from 490 MB to 13 MB, and its build time from 328 s to 159 s.

Source: the integer reflection `theorem/Dynamics/PolyIdentity.lean` (sparse polynomials, prime
monomial codes, soundness pattern), extended by a common denominator; the field structure that
the expressions are read in is the `grind` field structure of Lean core
(`Init/Grind/Ring/Field.lean`), which Mathlib instantiates for every field
(`Mathlib/Algebra/Field/Basic.lean`, `Field.toGrindField`).

Results.
* Expressions `QExpr` and their value `QExpr.denote` (in the `grind` field structure).
* Normal forms `QPoly`, their value `qeval` and the operations `scaleN`, `qadd`, `qpairs`,
  `qsumRounds`, `qsum`, `qmul`, `qpow`, `qsgn`, `qinv`, the flattening `qtoTerms`, the normal form
  `qtoQPoly`; their soundness under a nonzero denominator: `qeval_qadd`, `qeval_qsum`,
  `qeval_qmul`, `qeval_qpow`, `qeval_qinv`, `qevalSum_qtoTerms`, **`qeval_qtoQPoly`**.
* The check `qcheck` (variables below `n ≤ 1024`, normal form of `a − b` with empty numerator and
  nonzero denominator) and **`qeq_of_check`**: a passed check proves `a.denote ctx = b.denote ctx`
  in every field of characteristic zero.
* The tactic `qpoly_rfl`: reification of `lhs = rhs` over its atoms and `decide +kernel` on
  `qcheck`.

Family and connection conclusions.
* None: static algebra, a proof device for polynomial identities of model statements.
-/

namespace powerlib.Dynamics.QPolyIdentity
open powerlib.Dynamics.PolyIdentity

/-! ## Expressions -/

/-- Field expressions over numbered atoms: numerals, casts of numerals, variables, ring operations,
powers with literal exponents, inverse and division. -/
inductive QExpr where
  | num (k : ℕ)
  | natCast (k : ℕ)
  | intCast (k : ℤ)
  | var (i : ℕ)
  | neg (a : QExpr)
  | add (a b : QExpr)
  | sub (a b : QExpr)
  | mul (a b : QExpr)
  | pow (a : QExpr) (k : ℕ)
  | inv (a : QExpr)
  | div (a b : QExpr)

/-- The value of an expression in a `grind` field, the atoms read in the context `ctx`. -/
noncomputable def QExpr.denote {α : Type*} [Lean.Grind.Field α] (ctx : Lean.RArray α)
    (e : QExpr) : α :=
  @QExpr.rec (fun _ => α) (fun k => OfNat.ofNat k)
    (fun k => @NatCast.natCast α Lean.Grind.Semiring.natCast k)
    (fun k => @IntCast.intCast α Lean.Grind.Ring.intCast k) (fun i => ctx.get i) (fun _ ih => -ih)
    (fun _ _ iha ihb => iha + ihb) (fun _ _ iha ihb => iha - ihb) (fun _ _ iha ihb => iha * ihb)
    (fun _ k ih => ih ^ k) (fun _ ih => ih⁻¹) (fun _ _ iha ihb => iha / ihb) e

/-! ## Normal forms -/

noncomputable section

/-- A normal form: an integer sparse polynomial and a natural denominator, read as `p / d`. -/
abbrev QPoly := SPoly × ℕ

/-- Product with the natural number `k` (no copy for `k = 1`). -/
def scaleN (k : ℕ) (p : SPoly) : SPoly := Bool.rec (scale 1 k p) p (Nat.beq k 1)

/-- Sum of two normal forms: over the common denominator `d / gcd(d, e) · e`. -/
def qadd (p q : QPoly) : QPoly :=
  Bool.rec
    ((merge (scaleN (q.2 / Nat.gcd p.2 q.2) p.1) (scaleN (p.2 / Nat.gcd p.2 q.2) q.1),
      p.2 / Nat.gcd p.2 q.2 * q.2))
    (merge p.1 q.1, p.2) (Nat.beq p.2 q.2)

/-- One round of pairwise sums, with the pending unpaired element as the second argument. -/
def qpairs : List QPoly → Option QPoly → List QPoly :=
  @List.rec QPoly (fun _ => Option QPoly → List QPoly)
    (fun o => @Option.rec QPoly (fun _ => List QPoly) [] (fun p => [p]) o)
    (fun q _ ih o => @Option.rec QPoly (fun _ => List QPoly) (ih (some q))
      (fun p => qadd p q :: ih none) o)

/-- `k` rounds of pairwise sums, then the sum of what is left. -/
def qsumRounds : ℕ → List QPoly → QPoly :=
  @Nat.rec (fun _ => List QPoly → QPoly) (fun l => l.foldr qadd ([], 1))
    (fun _ ih l => @List.rec QPoly (fun _ => QPoly) ([], 1)
      (fun p l' _ => @List.rec QPoly (fun _ => QPoly) p (fun _ _ _ => tick (ih (qpairs l none)))
        l')
      l)

/-- The sum of a list of normal forms (`64` rounds of pairwise sums). -/
def qsum (l : List QPoly) : QPoly := qsumRounds 64 l

/-- Product: the product of the numerators over the product of the denominators. -/
def qmul (p q : QPoly) : QPoly := (mul p.1 q.1, Nat.mul p.2 q.2)

/-- Power. -/
def qpow (p : QPoly) (k : ℕ) : QPoly := (pow p.1 k, Nat.pow p.2 k)

/-- The sign `−1` (if `s`) applied to a normal form. -/
def qsgn (s : Bool) (p : QPoly) : QPoly := (sgn s p.1, p.2)

/-- The inverse of the one-term normal form `c · x^m / d`: `d c / |c|²` if `m = 1` (a constant)
and `d ≠ 0`, poisoned (denominator `0`) otherwise. -/
def qinvTerm (m : ℕ) (c : ℤ) (d : ℕ) : QPoly :=
  Bool.rec ([], 0) ([(1, Int.mul (d : ℤ) c)], Nat.mul c.natAbs c.natAbs)
    (Nat.beq m 1 && !Nat.beq d 0)

/-- The inverse of a normal form: `0` for `0`, `qinvTerm` for one term, poisoned otherwise. -/
def qinv (p : QPoly) : QPoly :=
  @List.rec (ℕ × ℤ) (fun _ => QPoly) (Bool.rec ([], 1) ([], 0) (Nat.beq p.2 0))
    (fun t r _ => @List.rec (ℕ × ℤ) (fun _ => QPoly) (qinvTerm t.1 t.2 p.2)
      (fun _ _ _ => ([], 0)) r) p.1

/-- The summands of `±e` (sign `s`), prepended to `acc`: sums and differences are flattened,
every other node is normalized. -/
def qtoTerms (e : QExpr) : Bool → List QPoly → List QPoly :=
  @QExpr.rec (fun _ => Bool → List QPoly → List QPoly)
    (fun k s acc => qsgn s (const k, 1) :: acc)
    (fun k s acc => qsgn s (const k, 1) :: acc)
    (fun k s acc => qsgn s (const k, 1) :: acc)
    (fun i s acc => qsgn s ([(code i, 1)], 1) :: acc)
    (fun _ ih s acc => tick (ih (!s) acc))
    (fun _ _ iha ihb s acc => tick (iha s (ihb s acc)))
    (fun _ _ iha ihb s acc => tick (iha s (ihb (!s) acc)))
    (fun _ _ iha ihb s acc => qsgn s (qmul (qsum (iha false [])) (qsum (ihb false []))) :: acc)
    (fun _ k ih s acc => qsgn s (qpow (qsum (ih false [])) k) :: acc)
    (fun _ ih s acc => qsgn s (qinv (qsum (ih false []))) :: acc)
    (fun _ _ iha ihb s acc =>
      qsgn s (qmul (qsum (iha false [])) (qinv (qsum (ihb false [])))) :: acc)
    e

/-- The normal form of an expression. -/
def qtoQPoly (e : QExpr) : QPoly := qsum (qtoTerms e false [])

/-- `qvarsLtK n e k`: every variable index of `e` is below `n`, and `k` (continuation form). -/
def qvarsLtK (n : ℕ) (e : QExpr) : Bool → Bool :=
  @QExpr.rec (fun _ => Bool → Bool) (fun _ k => k) (fun _ k => k) (fun _ k => k)
    (fun i k => Bool.rec false (tick k) (Nat.blt i n)) (fun _ ih k => tick (ih k))
    (fun _ _ iha ihb k => tick (iha (ihb k))) (fun _ _ iha ihb k => tick (iha (ihb k)))
    (fun _ _ iha ihb k => tick (iha (ihb k))) (fun _ _ ih k => tick (ih k))
    (fun _ ih k => tick (ih k)) (fun _ _ iha ihb k => tick (iha (ihb k))) e

/-- Every variable index is below `n`. -/
def qvarsLt (n : ℕ) (e : QExpr) : Bool := qvarsLtK n e true

/-- The check: `n` at most the number of codes (`1024`), all variable indices below `n`, and the
normal form of `a − b` has an empty numerator and a nonzero denominator. -/
def qcheck (n : ℕ) (a b : QExpr) : Bool :=
  Nat.ble n 1024 && qvarsLt n a && qvarsLt n b && (qtoQPoly (.sub a b)).1.isEmpty &&
    !Nat.beq (qtoQPoly (.sub a b)).2 0

end

/-! ## Soundness -/

section Soundness

variable {α : Type*} [Field α]

/-- The value of a normal form: numerator over denominator. -/
noncomputable def qeval (ctx : Lean.RArray α) (n : ℕ) (p : QPoly) : α := eval ctx n p.1 / p.2

/-- The value of a list of normal forms: the sum of their values. -/
noncomputable def qevalSum (ctx : Lean.RArray α) (n : ℕ) (l : List QPoly) : α :=
  (l.map (qeval ctx n)).sum

/-- Every normal form of the list has nonzero codes. -/
def QAllPos (l : List QPoly) : Prop := ∀ p ∈ l, Pos p.1

/-- Every normal form of the list has a nonzero denominator. -/
def AllNZ (l : List QPoly) : Prop := ∀ p ∈ l, p.2 ≠ 0

@[tmio T, powerlib_foundation] private theorem pos_nil' : Pos [] := fun _ h => by simp at h

@[tmio T, powerlib_foundation] private theorem pos_single {m : ℕ} {c : ℤ} (hm : m ≠ 0) :
    Pos [(m, c)] := fun t ht => by
  rcases List.mem_singleton.mp ht with rfl
  exact hm

@[tmio T, powerlib_foundation] private theorem qAllPos_cons {p : QPoly} {l : List QPoly}
    (hp : Pos p.1) (hl : QAllPos l) : QAllPos (p :: l) := fun r hr => by
  rcases List.mem_cons.mp hr with rfl | hr
  exacts [hp, hl r hr]

@[tmio T, powerlib_foundation] private theorem qAllPos_tail {p : QPoly} {l : List QPoly}
    (h : QAllPos (p :: l)) : QAllPos l := fun r hr => h r (List.mem_cons_of_mem _ hr)

@[tmio T, powerlib_foundation] private theorem allNZ_cons {p : QPoly} {l : List QPoly} :
    AllNZ (p :: l) ↔ p.2 ≠ 0 ∧ AllNZ l := by
  simp [AllNZ]

@[tmio T, powerlib_foundation] private theorem qevalSum_cons (ctx : Lean.RArray α) (n : ℕ)
    (p : QPoly) (l : List QPoly) :
    qevalSum ctx n (p :: l) = qeval ctx n p + qevalSum ctx n l := by
  simp [qevalSum]

@[tmio T, powerlib_foundation] theorem eval_scaleN (ctx : Lean.RArray α) {n : ℕ} (k : ℕ)
    {p : SPoly} (hn : n ≤ primes.length) (hp : Pos p) :
    eval ctx n (scaleN k p) = k * eval ctx n p := by
  unfold scaleN
  cases h : Nat.beq k 1
  · show eval ctx n (scale 1 k p) = _
    rw [eval_scale ctx _ hn one_ne_zero hp, mval_one]; simp
  · show eval ctx n p = _
    rw [Nat.eq_of_beq_eq_true h]; simp

@[tmio T, powerlib_foundation] theorem pos_scaleN (k : ℕ) {p : SPoly} (hp : Pos p) :
    Pos (scaleN k p) := by
  unfold scaleN
  cases Nat.beq k 1
  exacts [pos_scale _ one_ne_zero hp, hp]

@[tmio T, powerlib_foundation] theorem qadd_snd_ne_zero {p q : QPoly} (h : (qadd p q).2 ≠ 0) :
    p.2 ≠ 0 ∧ q.2 ≠ 0 := by
  unfold qadd at h
  cases hb : Nat.beq p.2 q.2
  · rw [hb] at h
    have h' : p.2 / Nat.gcd p.2 q.2 * q.2 ≠ 0 := h
    refine ⟨fun h0 => h' ?_, fun h0 => h' ?_⟩
    · rw [h0, Nat.zero_div, zero_mul]
    · rw [h0, mul_zero]
  · rw [hb] at h
    have h' : p.2 ≠ 0 := h
    exact ⟨h', Nat.eq_of_beq_eq_true hb ▸ h'⟩

@[tmio T, powerlib_foundation] theorem pos_qadd {p q : QPoly} (hp : Pos p.1) (hq : Pos q.1) :
    Pos (qadd p q).1 := by
  unfold qadd
  cases Nat.beq p.2 q.2
  exacts [pos_merge (pos_scaleN _ hp) (pos_scaleN _ hq), pos_merge hp hq]

@[tmio T, powerlib_foundation] theorem qeval_qadd [CharZero α] (ctx : Lean.RArray α) {n : ℕ}
    (hn : n ≤ primes.length) {p q : QPoly} (hp : Pos p.1) (hq : Pos q.1) (hd : p.2 ≠ 0)
    (he : q.2 ≠ 0) : qeval ctx n (qadd p q) = qeval ctx n p + qeval ctx n q := by
  obtain ⟨P, d⟩ := p
  obtain ⟨Q, e⟩ := q
  simp only at hp hq hd he
  have hd' : (d : α) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have he' : (e : α) ≠ 0 := Nat.cast_ne_zero.mpr he
  unfold qadd qeval
  cases hb : Nat.beq d e
  · show eval ctx n (merge (scaleN (e / Nat.gcd d e) P) (scaleN (d / Nat.gcd d e) Q)) /
      ((d / Nat.gcd d e * e : ℕ) : α) = eval ctx n P / d + eval ctx n Q / e
    have hg : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hd)
    have h1 : ((d / Nat.gcd d e : ℕ) : α) * (Nat.gcd d e : ℕ) = d := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left d e)]
    have h2 : ((e / Nat.gcd d e : ℕ) : α) * (Nat.gcd d e : ℕ) = e := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.gcd_dvd_right d e)]
    have hg' : ((Nat.gcd d e : ℕ) : α) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
    have h3 : ((d / Nat.gcd d e : ℕ) : α) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h1; exact hd' h1.symm
    have h4 : ((e / Nat.gcd d e : ℕ) : α) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h2; exact he' h2.symm
    rw [eval_merge, eval_scaleN ctx _ hn hp, eval_scaleN ctx _ hn hq, Nat.cast_mul]
    rw [div_add_div _ _ hd' he', div_eq_div_iff (mul_ne_zero h3 he') (mul_ne_zero hd' he')]
    rw [← h1, ← h2]
    ring
  · show eval ctx n (merge P Q) / (d : α) = eval ctx n P / d + eval ctx n Q / e
    rw [← Nat.eq_of_beq_eq_true hb, eval_merge, add_div]

@[tmio T, powerlib_foundation] private theorem qevalSum_qpairs [CharZero α] (ctx : Lean.RArray α)
    {n : ℕ} (hn : n ≤ primes.length) (l : List QPoly) (o : Option QPoly) (hl : QAllPos l)
    (ho : ∀ p, o = some p → Pos p.1) (hz : AllNZ (qpairs l o)) :
    AllNZ l ∧ (∀ p, o = some p → p.2 ≠ 0) ∧
      qevalSum ctx n (qpairs l o) = o.elim 0 (qeval ctx n) + qevalSum ctx n l := by
  induction l generalizing o with
  | nil =>
    cases o with
    | none => exact ⟨fun _ h => by simp at h, (fun _ h => by cases h), by simp [qpairs, qevalSum]⟩
    | some p =>
      have hz' : AllNZ [p] := hz
      exact ⟨fun _ h => by simp at h, (fun _ h => by cases h; exact hz' _ (by simp)),
        by simp [qpairs, qevalSum]⟩
  | cons q l ih =>
    cases o with
    | none =>
      have := ih (some q) (qAllPos_tail hl) (fun p h => by cases h; exact hl q (by simp)) hz
      refine ⟨allNZ_cons.mpr ⟨this.2.1 q rfl, this.1⟩, (fun _ h => by cases h), ?_⟩
      show qevalSum ctx n (qpairs l (some q)) = _
      rw [this.2.2, qevalSum_cons]; simp
    | some p =>
      have hz' : AllNZ (qadd p q :: qpairs l none) := hz
      obtain ⟨h0, hz''⟩ := allNZ_cons.mp hz'
      have hpq := qadd_snd_ne_zero h0
      have := ih none (qAllPos_tail hl) (fun _ h => by cases h) hz''
      refine ⟨allNZ_cons.mpr ⟨hpq.2, this.1⟩, (fun _ h => by cases h; exact hpq.1), ?_⟩
      show qevalSum ctx n (qadd p q :: qpairs l none) = _
      rw [qevalSum_cons, this.2.2, qeval_qadd ctx hn (ho p rfl) (hl q (by simp)) hpq.1 hpq.2,
        qevalSum_cons]
      simp; ring

@[tmio T, powerlib_foundation] private theorem qAllPos_qpairs {l : List QPoly}
    {o : Option QPoly} (hl : QAllPos l) (ho : ∀ p, o = some p → Pos p.1) :
    QAllPos (qpairs l o) := by
  induction l generalizing o with
  | nil =>
    cases o with
    | none => exact fun _ h => by simp [qpairs] at h
    | some p => exact qAllPos_cons (ho p rfl) (fun _ h => by simp at h)
  | cons q l ih =>
    cases o with
    | none => exact ih (qAllPos_tail hl) (fun p h => by cases h; exact hl q (by simp))
    | some p =>
      exact qAllPos_cons (pos_qadd (ho p rfl) (hl q (by simp)))
        (ih (qAllPos_tail hl) (fun _ h => by cases h))

@[tmio T, powerlib_foundation] private theorem qeval_foldr [CharZero α] (ctx : Lean.RArray α)
    {n : ℕ} (hn : n ≤ primes.length) (l : List QPoly) (hl : QAllPos l)
    (hz : (l.foldr qadd ([], 1)).2 ≠ 0) :
    AllNZ l ∧ qeval ctx n (l.foldr qadd ([], 1)) = qevalSum ctx n l := by
  induction l with
  | nil => exact ⟨fun _ h => by simp at h, by simp [qeval, qevalSum, eval_nil]⟩
  | cons r l ih =>
    rw [List.foldr_cons] at hz ⊢
    have h2 := qadd_snd_ne_zero hz
    have hpos : Pos (l.foldr qadd ([], 1)).1 := by
      clear ih hz h2
      induction l with
      | nil => exact pos_nil'
      | cons s l ih' =>
        rw [List.foldr_cons]
        exact pos_qadd (hl s (by simp)) (ih' (qAllPos_cons (hl r (by simp))
          (qAllPos_tail (qAllPos_tail hl))))
    have := ih (qAllPos_tail hl) h2.2
    refine ⟨allNZ_cons.mpr ⟨h2.1, this.1⟩, ?_⟩
    rw [qeval_qadd ctx hn (hl r (by simp)) hpos h2.1 h2.2, this.2, qevalSum_cons]

@[tmio T, powerlib_foundation] private theorem pos_foldr' {l : List QPoly} (h : QAllPos l) :
    Pos (l.foldr qadd ([], 1)).1 := by
  induction l with
  | nil => exact pos_nil'
  | cons r l ih => exact pos_qadd (h r (by simp)) (ih (qAllPos_tail h))

@[tmio T, powerlib_foundation] theorem qeval_qsumRounds [CharZero α] (ctx : Lean.RArray α) {n : ℕ}
    (hn : n ≤ primes.length) (k : ℕ) (l : List QPoly) (hl : QAllPos l)
    (hz : (qsumRounds k l).2 ≠ 0) :
    AllNZ l ∧ qeval ctx n (qsumRounds k l) = qevalSum ctx n l := by
  induction k generalizing l with
  | zero => exact qeval_foldr ctx hn l hl hz
  | succ k ih =>
    match l with
    | [] => exact ⟨fun _ h => by simp at h, by simp [qsumRounds, qeval, qevalSum, eval_nil]⟩
    | [p] =>
      have hz' : p.2 ≠ 0 := hz
      exact ⟨allNZ_cons.mpr ⟨hz', fun _ h => by simp at h⟩, by simp [qsumRounds, qevalSum]⟩
    | p :: q :: l =>
      have hz' : (qsumRounds k (qpairs (p :: q :: l) none)).2 ≠ 0 := hz
      have hpl := qAllPos_qpairs (o := none) hl (fun _ h => by cases h)
      obtain ⟨h1, h2⟩ := ih _ hpl hz'
      obtain ⟨h3, -, h4⟩ := qevalSum_qpairs ctx hn (p :: q :: l) none hl (fun _ h => by cases h) h1
      refine ⟨h3, ?_⟩
      show qeval ctx n (qsumRounds k (qpairs (p :: q :: l) none)) = _
      rw [h2, h4]; simp

@[tmio T, powerlib_foundation] theorem pos_qsumRounds {k : ℕ} {l : List QPoly}
    (h : QAllPos l) : Pos (qsumRounds k l).1 := by
  induction k generalizing l with
  | zero => exact pos_foldr' h
  | succ k ih =>
    match l with
    | [] => exact pos_nil'
    | [p] => exact h p (by simp)
    | p :: q :: l =>
      show Pos (qsumRounds k (qpairs (p :: q :: l) none)).1
      exact ih (qAllPos_qpairs h (fun _ h => by cases h))

@[tmio T, powerlib_foundation] theorem qeval_qsum [CharZero α] (ctx : Lean.RArray α) {n : ℕ}
    (hn : n ≤ primes.length) (l : List QPoly) (hl : QAllPos l) (hz : (qsum l).2 ≠ 0) :
    AllNZ l ∧ qeval ctx n (qsum l) = qevalSum ctx n l :=
  qeval_qsumRounds ctx hn _ l hl hz

@[tmio T, powerlib_foundation] theorem pos_qsum {l : List QPoly} (h : QAllPos l) :
    Pos (qsum l).1 :=
  pos_qsumRounds h

@[tmio T, powerlib_foundation] theorem qeval_qmul (ctx : Lean.RArray α) {n : ℕ}
    (hn : n ≤ primes.length) {p q : QPoly} (hp : Pos p.1) (hq : Pos q.1)
    (hz : (qmul p q).2 ≠ 0) :
    p.2 ≠ 0 ∧ q.2 ≠ 0 ∧ qeval ctx n (qmul p q) = qeval ctx n p * qeval ctx n q := by
  have hz' : p.2 * q.2 ≠ 0 := hz
  refine ⟨left_ne_zero_of_mul hz', right_ne_zero_of_mul hz', ?_⟩
  show eval ctx n (mul p.1 q.1) / ((p.2 * q.2 : ℕ) : α) = _
  rw [eval_mul ctx hn hp hq, Nat.cast_mul, qeval, qeval, mul_div_mul_comm]

@[tmio T, powerlib_foundation] theorem pos_qmul {p q : QPoly} (hp : Pos p.1) (hq : Pos q.1) :
    Pos (qmul p q).1 :=
  pos_mul hp hq

@[tmio T, powerlib_foundation] theorem qeval_qpow (ctx : Lean.RArray α) {n : ℕ}
    (hn : n ≤ primes.length) {p : QPoly} (hp : Pos p.1) (k : ℕ) (hz : (qpow p k).2 ≠ 0) :
    (k ≠ 0 → p.2 ≠ 0) ∧ qeval ctx n (qpow p k) = qeval ctx n p ^ k := by
  have hz' : p.2 ^ k ≠ 0 := hz
  refine ⟨fun hk h0 => hz' (by rw [h0, zero_pow hk]), ?_⟩
  show eval ctx n (pow p.1 k) / ((p.2 ^ k : ℕ) : α) = _
  rw [eval_pow ctx hn hp, Nat.cast_pow, qeval, div_pow]

@[tmio T, powerlib_foundation] theorem pos_qpow {p : QPoly} (hp : Pos p.1) (k : ℕ) :
    Pos (qpow p k).1 :=
  pos_pow hp k

@[tmio T, powerlib_foundation] theorem qeval_qsgn (ctx : Lean.RArray α) {n : ℕ}
    (hn : n ≤ primes.length) (s : Bool) {p : QPoly} (hp : Pos p.1) :
    qeval ctx n (qsgn s p) = (if s then -1 else 1) * qeval ctx n p := by
  show eval ctx n (sgn s p.1) / (p.2 : α) = _
  rw [eval_sgn ctx hn s hp, qeval, mul_div_assoc]

@[tmio T, powerlib_foundation] theorem pos_qsgn (s : Bool) {p : QPoly} (hp : Pos p.1) :
    Pos (qsgn s p).1 :=
  pos_sgn s hp

@[tmio T, powerlib_foundation] theorem qeval_qinv [CharZero α] (ctx : Lean.RArray α) {n : ℕ}
    {p : QPoly} (hz : (qinv p).2 ≠ 0) :
    p.2 ≠ 0 ∧ qeval ctx n (qinv p) = (qeval ctx n p)⁻¹ := by
  obtain ⟨P, d⟩ := p
  cases P with
  | nil =>
    unfold qinv at hz ⊢
    cases hb : Nat.beq d 0
    · have hd : d ≠ 0 := Nat.ne_of_beq_eq_false hb
      refine ⟨hd, ?_⟩
      show qeval ctx n ([], 1) = _
      simp [qeval, eval_nil]
    · rw [hb] at hz; exact absurd rfl hz
  | cons t r =>
    obtain ⟨m, c⟩ := t
    cases r with
    | cons _ _ =>
      unfold qinv at hz; exact absurd rfl hz
    | nil =>
      have hz' : (qinvTerm m c d).2 ≠ 0 := hz
      unfold qinvTerm at hz'
      cases hb : (Nat.beq m 1 && !Nat.beq d 0)
      · rw [hb] at hz'; exact absurd rfl hz'
      · rw [hb] at hz'
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
        have hm : m = 1 := Nat.eq_of_beq_eq_true hb.1
        have hd : d ≠ 0 := Nat.ne_of_beq_eq_false hb.2
        have hc : c ≠ 0 := by
          intro h0; apply hz'; rw [h0]; rfl
        subst hm
        refine ⟨hd, ?_⟩
        show qeval ctx n (qinvTerm 1 c d) = _
        unfold qinvTerm
        rw [show (Nat.beq 1 1 && !Nat.beq d 0) = true from by
          simp only [Bool.and_eq_true, Bool.not_eq_true']; exact ⟨rfl, hb.2⟩]
        show eval ctx n [(1, Int.mul (d : ℤ) c)] / ((c.natAbs * c.natAbs : ℕ) : α) =
          (eval ctx n [(1, c)] / (d : α))⁻¹
        have hc' : (c : α) ≠ 0 := Int.cast_ne_zero.mpr hc
        have hd' : (d : α) ≠ 0 := Nat.cast_ne_zero.mpr hd
        have habs : ((c.natAbs * c.natAbs : ℕ) : α) = (c : α) * c := by
          have h : ((c.natAbs * c.natAbs : ℕ) : ℤ) = c * c := by
            rw [Nat.cast_mul]; exact Int.natAbs_mul_self' c
          have h' := congrArg (Int.cast (R := α)) h
          rwa [Int.cast_natCast, Int.cast_mul] at h'
        simp only [eval_cons, eval_nil, mval_one, mul_one, add_zero, habs, Int.mul_def,
          Int.cast_mul, Int.cast_natCast]
        field_simp

@[tmio T, powerlib_foundation] theorem pos_qinv {p : QPoly} : Pos (qinv p).1 := by
  obtain ⟨P, d⟩ := p
  unfold qinv
  cases P with
  | nil => cases Nat.beq d 0 <;> exact pos_nil'
  | cons t r =>
    cases r with
    | cons _ _ => exact pos_nil'
    | nil =>
      show Pos (qinvTerm t.1 t.2 d).1
      unfold qinvTerm
      cases (Nat.beq t.1 1 && !Nat.beq d 0)
      · exact pos_nil'
      · exact pos_single one_ne_zero

@[tmio T, powerlib_foundation] private theorem qvarsLtK_eq (n : ℕ) (e : QExpr) (k : Bool) :
    qvarsLtK n e k = (qvarsLt n e && k) := by
  unfold qvarsLt
  induction e generalizing k with
  | var i =>
    show Bool.rec false (tick k) (Nat.blt i n) = (Bool.rec false (tick true) (Nat.blt i n) && k)
    cases Nat.blt i n <;> rfl
  | neg a ih => exact ih k
  | pow a _ ih => exact ih k
  | inv a ih => exact ih k
  | add a b iha ihb =>
    show qvarsLtK n a (qvarsLtK n b k) = (qvarsLtK n a (qvarsLtK n b true) && k)
    rw [iha, ihb, iha (qvarsLtK n b true), ihb, Bool.and_true, Bool.and_assoc]
  | sub a b iha ihb =>
    show qvarsLtK n a (qvarsLtK n b k) = (qvarsLtK n a (qvarsLtK n b true) && k)
    rw [iha, ihb, iha (qvarsLtK n b true), ihb, Bool.and_true, Bool.and_assoc]
  | mul a b iha ihb =>
    show qvarsLtK n a (qvarsLtK n b k) = (qvarsLtK n a (qvarsLtK n b true) && k)
    rw [iha, ihb, iha (qvarsLtK n b true), ihb, Bool.and_true, Bool.and_assoc]
  | div a b iha ihb =>
    show qvarsLtK n a (qvarsLtK n b k) = (qvarsLtK n a (qvarsLtK n b true) && k)
    rw [iha, ihb, iha (qvarsLtK n b true), ihb, Bool.and_true, Bool.and_assoc]
  | num _ => exact (Bool.true_and k).symm
  | natCast _ => exact (Bool.true_and k).symm
  | intCast _ => exact (Bool.true_and k).symm

@[tmio T, powerlib_foundation] private theorem qvarsLt_bin {n : ℕ} {a b : QExpr}
    {f : QExpr → QExpr → QExpr} (hf : ∀ k, qvarsLtK n (f a b) k = qvarsLtK n a (qvarsLtK n b k))
    (h : qvarsLt n (f a b) = true) : qvarsLt n a = true ∧ qvarsLt n b = true := by
  rw [qvarsLt, hf, qvarsLtK_eq] at h
  exact Bool.and_eq_true _ _ ▸ h

@[tmio T, powerlib_foundation] theorem qAllPos_qtoTerms (e : QExpr) (s : Bool)
    {acc : List QPoly} (hacc : QAllPos acc) : QAllPos (qtoTerms e s acc) := by
  have nil : QAllPos [] := fun _ h => by simp at h
  induction e generalizing s acc with
  | add a b iha ihb => exact iha _ (ihb _ hacc)
  | sub a b iha ihb => exact iha _ (ihb _ hacc)
  | neg a ih => exact ih _ hacc
  | mul a b iha ihb =>
    exact qAllPos_cons (pos_qsgn s (pos_qmul (pos_qsum (iha false nil))
      (pos_qsum (ihb false nil)))) hacc
  | pow a k ih => exact qAllPos_cons (pos_qsgn s (pos_qpow (pos_qsum (ih false nil)) k)) hacc
  | inv a _ => exact qAllPos_cons (pos_qsgn s pos_qinv) hacc
  | div a b iha _ =>
    exact qAllPos_cons (pos_qsgn s (pos_qmul (pos_qsum (iha false nil)) pos_qinv)) hacc
  | var i => exact qAllPos_cons (pos_qsgn s (pos_single (code_ne_zero i))) hacc
  | num k => exact qAllPos_cons (pos_qsgn s (pos_const k)) hacc
  | natCast k => exact qAllPos_cons (pos_qsgn s (pos_const k)) hacc
  | intCast k => exact qAllPos_cons (pos_qsgn s (pos_const k)) hacc

@[tmio T, powerlib_foundation] private theorem denote_num (ctx : Lean.RArray α) (k : ℕ) :
    (QExpr.num k).denote ctx = (k : α) :=
  Semiring.toGrindSemiring_ofNat α k

@[tmio T, powerlib_foundation] theorem qevalSum_qtoTerms [CharZero α] (ctx : Lean.RArray α) {n : ℕ}
    (hn : n ≤ primes.length) (e : QExpr) (s : Bool) (acc : List QPoly) (hacc : QAllPos acc)
    (he : qvarsLt n e = true) (hz : AllNZ (qtoTerms e s acc)) :
    AllNZ acc ∧ qevalSum ctx n (qtoTerms e s acc) =
      (if s then -1 else 1) * e.denote ctx + qevalSum ctx n acc := by
  have nil : QAllPos [] := fun _ h => by simp at h
  have e0 : qevalSum ctx n ([] : List QPoly) = 0 := rfl
  induction e generalizing s acc with
  | add a b iha ihb =>
    have he' := qvarsLt_bin (f := QExpr.add) (fun _ => rfl) he
    have hz' : AllNZ (qtoTerms a s (qtoTerms b s acc)) := hz
    obtain ⟨h1, h2⟩ := iha s _ (qAllPos_qtoTerms b s hacc) he'.1 hz'
    obtain ⟨h3, h4⟩ := ihb s acc hacc he'.2 h1
    refine ⟨h3, ?_⟩
    show qevalSum ctx n (qtoTerms a s (qtoTerms b s acc)) = _
    rw [h2, h4]
    show _ = _ * (a.denote ctx + b.denote ctx) + _
    ring
  | sub a b iha ihb =>
    have he' := qvarsLt_bin (f := QExpr.sub) (fun _ => rfl) he
    have hz' : AllNZ (qtoTerms a s (qtoTerms b (!s) acc)) := hz
    obtain ⟨h1, h2⟩ := iha s _ (qAllPos_qtoTerms _ _ hacc) he'.1 hz'
    obtain ⟨h3, h4⟩ := ihb _ acc hacc he'.2 h1
    refine ⟨h3, ?_⟩
    show qevalSum ctx n (qtoTerms a s (qtoTerms b (!s) acc)) = _
    rw [h2, h4]
    show _ = _ * (a.denote ctx - b.denote ctx) + _
    cases s <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> ring
  | neg a ih =>
    obtain ⟨h1, h2⟩ := ih (!s) acc hacc he hz
    refine ⟨h1, ?_⟩
    show qevalSum ctx n (qtoTerms a (!s) acc) = _
    rw [h2]
    show _ = _ * (-a.denote ctx) + _
    cases s <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> ring
  | mul a b iha ihb =>
    have he' := qvarsLt_bin (f := QExpr.mul) (fun _ => rfl) he
    have ha := qAllPos_qtoTerms a false nil
    have hb := qAllPos_qtoTerms b false nil
    have hz' : AllNZ (qsgn s (qmul (qsum (qtoTerms a false [])) (qsum (qtoTerms b false []))) ::
      acc) := hz
    obtain ⟨h0, h1⟩ := allNZ_cons.mp hz'
    obtain ⟨h2, h3, h4⟩ := qeval_qmul ctx hn (pos_qsum ha) (pos_qsum hb) h0
    obtain ⟨h5, h6⟩ := qeval_qsum ctx hn _ ha h2
    obtain ⟨h7, h8⟩ := qeval_qsum ctx hn _ hb h3
    refine ⟨h1, ?_⟩
    show qevalSum ctx n
      (qsgn s (qmul (qsum (qtoTerms a false [])) (qsum (qtoTerms b false []))) :: acc) = _
    rw [qevalSum_cons, qeval_qsgn ctx hn s (pos_qmul (pos_qsum ha) (pos_qsum hb)), h4, h6, h8,
      (iha false [] nil he'.1 h5).2, (ihb false [] nil he'.2 h7).2, e0]
    show _ = _ * (a.denote ctx * b.denote ctx) + _
    simp
  | pow a k ih =>
    have ha := qAllPos_qtoTerms a false nil
    have hz' : AllNZ (qsgn s (qpow (qsum (qtoTerms a false [])) k) :: acc) := hz
    obtain ⟨h0, h1⟩ := allNZ_cons.mp hz'
    obtain ⟨-, h4⟩ := qeval_qpow ctx hn (pos_qsum ha) k h0
    refine ⟨h1, ?_⟩
    show qevalSum ctx n (qsgn s (qpow (qsum (qtoTerms a false [])) k) :: acc) = _
    rw [qevalSum_cons, qeval_qsgn ctx hn s (pos_qpow (pos_qsum ha) k), h4]
    show _ = _ * (a.denote ctx ^ k) + _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have h2 := (qeval_qpow ctx hn (pos_qsum ha) k h0).1 hk.ne'
      obtain ⟨h5, h6⟩ := qeval_qsum ctx hn _ ha h2
      rw [h6, (ih false [] nil he h5).2, e0]
      simp
  | inv a ih =>
    have ha := qAllPos_qtoTerms a false nil
    have hz' : AllNZ (qsgn s (qinv (qsum (qtoTerms a false []))) :: acc) := hz
    obtain ⟨h0, h1⟩ := allNZ_cons.mp hz'
    obtain ⟨h2, h4⟩ := qeval_qinv ctx h0
    obtain ⟨h5, h6⟩ := qeval_qsum ctx hn _ ha h2
    refine ⟨h1, ?_⟩
    show qevalSum ctx n (qsgn s (qinv (qsum (qtoTerms a false []))) :: acc) = _
    rw [qevalSum_cons, qeval_qsgn ctx hn s pos_qinv, h4, h6, (ih false [] nil he h5).2, e0]
    show _ = _ * (a.denote ctx)⁻¹ + _
    simp
  | div a b iha ihb =>
    have he' := qvarsLt_bin (f := QExpr.div) (fun _ => rfl) he
    have ha := qAllPos_qtoTerms a false nil
    have hb := qAllPos_qtoTerms b false nil
    have hz' : AllNZ (qsgn s (qmul (qsum (qtoTerms a false []))
      (qinv (qsum (qtoTerms b false [])))) :: acc) := hz
    obtain ⟨h0, h1⟩ := allNZ_cons.mp hz'
    obtain ⟨h2, h3, h4⟩ := qeval_qmul ctx hn (pos_qsum ha) pos_qinv h0
    obtain ⟨h3', h4'⟩ := qeval_qinv ctx h3
    obtain ⟨h5, h6⟩ := qeval_qsum ctx hn _ ha h2
    obtain ⟨h7, h8⟩ := qeval_qsum ctx hn _ hb h3'
    refine ⟨h1, ?_⟩
    show qevalSum ctx n (qsgn s (qmul (qsum (qtoTerms a false []))
      (qinv (qsum (qtoTerms b false [])))) :: acc) = _
    rw [qevalSum_cons, qeval_qsgn ctx hn s (pos_qmul (pos_qsum ha) pos_qinv), h4, h4', h6, h8,
      (iha false [] nil he'.1 h5).2, (ihb false [] nil he'.2 h7).2, e0]
    show _ = _ * (a.denote ctx / b.denote ctx) + _
    simp [div_eq_mul_inv]
  | var i =>
    have hi : i < n := by
      have he' : Bool.rec false (tick true) (Nat.blt i n) = true := he
      cases h : Nat.blt i n
      · rw [h] at he'; exact absurd he' Bool.false_ne_true
      · exact Nat.blt_eq.mp h
    refine ⟨(allNZ_cons.mp hz).2, ?_⟩
    show qevalSum ctx n (qsgn s ([(code i, 1)], 1) :: acc) = _
    rw [qevalSum_cons, qeval_qsgn ctx hn s (pos_single (code_ne_zero i))]
    show _ * (eval ctx n [(code i, 1)] / ((1 : ℕ) : α)) + _ = _ * ctx.get i + _
    rw [eval_cons, eval_nil, mval_code ctx hn hi]
    simp
  | num k =>
    refine ⟨(allNZ_cons.mp hz).2, ?_⟩
    show qevalSum ctx n (qsgn s (const k, 1) :: acc) = _
    rw [qevalSum_cons, qeval_qsgn ctx hn s (pos_const k), qeval, eval_const, denote_num]
    simp
  | natCast k =>
    refine ⟨(allNZ_cons.mp hz).2, ?_⟩
    show qevalSum ctx n (qsgn s (const k, 1) :: acc) = _
    rw [qevalSum_cons, qeval_qsgn ctx hn s (pos_const k), qeval, eval_const]
    show _ * (((k : ℤ) : α) / ((1 : ℕ) : α)) + _ = _ * (k : α) + _
    simp
  | intCast k =>
    refine ⟨(allNZ_cons.mp hz).2, ?_⟩
    show qevalSum ctx n (qsgn s (const k, 1) :: acc) = _
    rw [qevalSum_cons, qeval_qsgn ctx hn s (pos_const k), qeval, eval_const]
    show _ * ((k : α) / ((1 : ℕ) : α)) + _ = _ * (k : α) + _
    simp

@[tmio T, powerlib_foundation] theorem qeval_qtoQPoly [CharZero α] (ctx : Lean.RArray α) {n : ℕ}
    (hn : n ≤ primes.length) (e : QExpr) (he : qvarsLt n e = true)
    (hz : (qtoQPoly e).2 ≠ 0) : qeval ctx n (qtoQPoly e) = e.denote ctx := by
  have nil : QAllPos [] := fun _ h => by simp at h
  obtain ⟨h1, h2⟩ := qeval_qsum ctx hn _ (qAllPos_qtoTerms e false nil) hz
  rw [qtoQPoly, h2, (qevalSum_qtoTerms ctx hn e false [] nil he h1).2]
  simp [qevalSum]

/-- **Soundness of the check**: a passed check proves the identity in every field of
characteristic zero. -/
@[tmio T, powerlib_foundation] theorem qeq_of_check [CharZero α] (ctx : Lean.RArray α) (n : ℕ)
    (a b : QExpr) (h : qcheck n a b = true) : a.denote ctx = b.denote ctx := by
  simp only [qcheck, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hn, ha⟩, hb⟩, h0⟩, hd⟩ := h
  have hn' : n ≤ primes.length := primes_length ▸ Nat.ble_eq.mp hn
  have hab : qvarsLt n (.sub a b) = true := by
    show qvarsLtK n a (qvarsLtK n b true) = true
    rw [qvarsLtK_eq, show qvarsLtK n b true = qvarsLt n b from rfl, ha, hb]; rfl
  have h1 := qeval_qtoQPoly ctx hn' (.sub a b) hab (Nat.ne_of_beq_eq_false hd)
  rw [qeval, h0, eval_nil, zero_div] at h1
  exact sub_eq_zero.mp h1.symm

end Soundness

/-! ## The tactic -/

section Tactic
open Lean Meta Elab Tactic

/-- Does the expression contain no variable? -/
def QExpr.closed : QExpr → Bool
  | .var _ => false
  | .neg a | .pow a _ | .inv a => a.closed
  | .add a b | .sub a b | .mul a b | .div a b => a.closed && b.closed
  | _ => true

/-- The `Lean.Expr` of an expression (raw literals for the natural and integer data). -/
partial def QExpr.toLeanExpr : QExpr → Lean.Expr
  | .num k => mkApp (mkConst ``QExpr.num) (mkRawNatLit k)
  | .natCast k => mkApp (mkConst ``QExpr.natCast) (mkRawNatLit k)
  | .intCast k => mkApp (mkConst ``QExpr.intCast) (match k with
    | .ofNat m => mkApp (mkConst ``Int.ofNat) (mkRawNatLit m)
    | .negSucc m => mkApp (mkConst ``Int.negSucc) (mkRawNatLit m))
  | .var i => mkApp (mkConst ``QExpr.var) (mkRawNatLit i)
  | .neg a => mkApp (mkConst ``QExpr.neg) a.toLeanExpr
  | .add a b => mkApp2 (mkConst ``QExpr.add) a.toLeanExpr b.toLeanExpr
  | .sub a b => mkApp2 (mkConst ``QExpr.sub) a.toLeanExpr b.toLeanExpr
  | .mul a b => mkApp2 (mkConst ``QExpr.mul) a.toLeanExpr b.toLeanExpr
  | .pow a k => mkApp2 (mkConst ``QExpr.pow) a.toLeanExpr (mkRawNatLit k)
  | .inv a => mkApp (mkConst ``QExpr.inv) a.toLeanExpr
  | .div a b => mkApp2 (mkConst ``QExpr.div) a.toLeanExpr b.toLeanExpr

/-- The atoms met so far, the index of every syntactic form met, and whether an inverse or a
quotient was kept as an atom (its inverted expression has an atom). -/
abbrev Atoms := Array Lean.Expr × Std.HashMap Lean.Expr ℕ × Bool

/-- Reification of a field expression into `QExpr` over the atoms: an inverse or a quotient is
taken apart only when the inverted expression has no atom. Atoms are identified up to reducible
definitional equality, as in `ring`; metadata is ignored. -/
partial def qreify (α : Lean.Expr) (e : Lean.Expr) : StateT Atoms MetaM QExpr := do
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[t, _, _, _, a, b]) => if t == α then bin .add a b else atom e
  | (``HSub.hSub, #[t, _, _, _, a, b]) => if t == α then bin .sub a b else atom e
  | (``HMul.hMul, #[t, _, _, _, a, b]) => if t == α then bin .mul a b else atom e
  | (``HDiv.hDiv, #[t, _, _, _, a, b]) =>
    if t == α then
      let s ← get
      let b' ← qreify α b
      if b'.closed then return .div (← qreify α a) b'
      set s
      modify fun (as, m, _) => (as, m, true)
      atom e
    else atom e
  | (``Neg.neg, #[t, _, a]) => if t == α then return .neg (← qreify α a) else atom e
  | (``Inv.inv, #[t, _, a]) =>
    if t == α then
      let s ← get
      let a' ← qreify α a
      if a'.closed then return .inv a'
      set s
      modify fun (as, m, _) => (as, m, true)
      atom e
    else atom e
  | (``HPow.hPow, #[t, tn, _, _, a, n]) =>
    if t == α && (← whnfR tn).isConstOf ``Nat then
      match ← (evalNat (← instantiateMVars n)).run with
      | some k => return .pow (← qreify α a) k
      | none => atom e
    else atom e
  | (``OfNat.ofNat, #[t, n, _]) =>
    match n.rawNatLit? with
    | some k => if t == α then return .num k else atom e
    | none => atom e
  | (``Nat.cast, #[t, _, n]) =>
    match (← instantiateMVars n).nat? with
    | some k => if t == α then return .natCast k else atom e
    | none => atom e
  | (``Int.cast, #[t, _, n]) =>
    match (← instantiateMVars n).int? with
    | some k => if t == α then return .intCast k else atom e
    | none => atom e
  | _ => atom e
where
  bin (f : QExpr → QExpr → QExpr) (a b : Lean.Expr) : StateT Atoms MetaM QExpr := do
    return f (← qreify α a) (← qreify α b)
  atom (e : Lean.Expr) : StateT Atoms MetaM QExpr := do
    let (as, m, o) ← get
    if let some i := m[e]? then return .var i
    let h := e.toHeadIndex
    let k := e.headNumArgs
    for hi : i in [:as.size] do
      let a := as[i]
      if a.toHeadIndex == h && a.headNumArgs == k then
        if ← (try withReducible (isDefEq e a) catch _ => pure false) then
          set (as, m.insert e i, o)
          return .var i
    set (as.push e, m.insert e as.size, o)
    return .var as.size

/-- The reification of the goal `lhs = rhs`: the type, `lhs`, the two expressions, the atoms, and
whether an inverse or a quotient was kept as an atom. -/
def qreifyGoal (g : MVarId) :
    MetaM (Lean.Expr × Lean.Expr × QExpr × QExpr × Array Lean.Expr × Bool) := do
  let t ← instantiateMVars (← whnfR (← g.getType))
  let some (α, lhs, rhs) := t.eq? | throwError "qpoly_rfl: the goal is not an equality"
  let ((a, b), (atoms, _, o)) ←
    (do return (← qreify α lhs, ← qreify α rhs)).run (#[], {}, false)
  return (α, lhs, a, b, atoms, o)

/-- `qpoly_rfl` closes a goal `lhs = rhs` in a field of characteristic zero that is a polynomial
identity with rational coefficients in its atoms: the two sides are reified, and the normal form
of `lhs − rhs` is computed and found zero by the kernel (`decide +kernel` on `qcheck`); soundness
is `qeq_of_check`. When an inverse or a quotient of an expression with atoms occurs, the goal is
first rewritten with `div_eq_mul_inv`, `mul_inv`, `inv_pow`, `inv_inv`, `inv_neg` (as `ring`
reads inverses of monomials), and the inverses of atoms are atoms. -/
elab "qpoly_rfl" : tactic => do
  let mut r ← qreifyGoal (← getMainGoal)
  if r.2.2.2.2.2 then
    try evalTactic (← `(tactic| simp only [div_eq_mul_inv, mul_inv, ← inv_pow, inv_inv, inv_neg]))
    catch _ => pure ()
    if (← getGoals).isEmpty then return
    r ← qreifyGoal (← getMainGoal)
  let (α, lhs, a, b, atoms, _) := r
  let g ← getMainGoal
  let u ← getDecLevel α
  let instF ← synthInstance (mkApp (mkConst ``Field [u]) α)
  let instC ← synthInstance (← mkAppOptM ``CharZero #[α, none])
  let ctx ← if h : 0 < atoms.size then RArray.toExpr α id (RArray.ofArray atoms h)
    else pure (mkApp2 (mkConst ``Lean.RArray.leaf [u]) α lhs)
  let aE := a.toLeanExpr
  let bE := b.toLeanExpr
  let n := mkRawNatLit atoms.size
  let hty ← mkEq (mkApp3 (mkConst ``qcheck) n aE bE) (mkConst ``Bool.true)
  let hmv ← mkFreshExprMVar hty
  g.assign (mkAppN (mkConst ``qeq_of_check [u]) #[α, instF, instC, ctx, n, aE, bE, hmv])
  replaceMainGoal [hmv.mvarId!]
  try evalTactic (← `(tactic| decide +kernel))
  catch _ =>
    throwError "qpoly_rfl: the normal form of lhs − rhs is not zero, over the {atoms.size} \
      atoms {atoms.toList.take 40}"

end Tactic

end powerlib.Dynamics.QPolyIdentity
