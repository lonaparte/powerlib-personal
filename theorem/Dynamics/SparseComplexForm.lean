import theorem.Dynamics.SparsePolyCertificate

/-! # Kernel-checked closed forms of complex expressions over sparse integer polynomials

A *closed form* of a complex number `X` over the real point `L` is a positive integer `c`, a list
of exponents `ns` of fixed real factors `FS = [f₀, f₁, …]` (sparse polynomials) and two sparse
polynomials `r`, `j` with
`X · c · f₀(L)^{n₀} f₁(L)^{n₁} ⋯ = r(L) + j(L) i`. This file computes closed forms of complex
expressions built from atoms with known closed forms (`CE`: sums, products, conjugates, real
and imaginary parts, multiplication by `i`, division by positive integers) by executable
polynomial arithmetic (`SparseComplexForm.form`), proves the computation sound once
(`form_sound`), and reduces the claim that a given closed form is correct to one Boolean check
decided by the kernel (`step`, `step_inv` for inverses). Polynomials are lists of terms
`(coefficient, code)` with the monomial `∏ xᵢ^{kᵢ}` coded as `∏ pᵢ^{kᵢ} − 1` over the primes
`pᵢ` (`primes`), so that the product of monomials is the product of the shifted codes
(`mulCode`, `monN_mulCode`) and comparisons are single natural-number comparisons.

Scope.
* Generic: complex expressions whose atoms have closed forms over one fixed list of real factors,
  each nonzero at the point. The executable functions use list recursors and Boolean tests, so
  kernel evaluation builds no decidability proofs; the order of codes fixes only the canonical
  form of results, never their value. Monomials in at most 12 variables (`primes`); the
  translation from the exponent lists of `SparsePolyCertificate` is `encode` (`pv_encode`).

Source: the reflection pattern of `theorem/Dynamics/SparsePolyCertificate.lean` (sparse integer
polynomials with list exponents, `merge`, `lincomb_eq_zero`); the coding of monomials by prime
factorizations (`Nat.factorization_mul`).

Results.
* Values: `monN`, `pv`, `mulCode`, `canonP`; `monN_mul`, `monN_mulCode`, `pv_mergeP`, `pv_mulTP`,
  `pv_mulP`, `pv_canonP`,
  `pv_negP`, `pv_cst`, `pv_one`, `pv_powP`, `pv_denP_nil`, `pv_denP_cons`, `pv_denP_zadd`,
  `denP_ne`, `pBeq_eq`.
* Translation: `codeOf`, `encode`; **`pv_encode`**, **`pv_encode_len`**.
* Closed forms: `CForm`, `CE`, `CE.eval`, `form`, `matchF`, `check`, `checkInv`;
  **`form_sound`**, **`match_sound`**, **`step`**, **`step_inv`**, `real_form`, `real_of_form`.

Corrections.
None: new generic infrastructure (complex rational closed forms on top of
`SparsePolyCertificate`).

Family and connection conclusions.
None: exact polynomial algebra; no family membership is stated.
-/

noncomputable section

namespace powerlib.Dynamics.SparseComplexForm

open Complex
open powerlib.Dynamics.SparsePolyCertificate (isZero intBeq isZero_eq intBeq_eq evalMon eval Poly)

/-- A sparse polynomial with packed monomials: the term `(a, n)` is `a · ∏ xᵢ^{kᵢ}` with
`n + 1 = ∏ pᵢ^{kᵢ}` (`primes`). -/
abbrev PPoly := List (ℤ × ℕ)

/-- The primes coding the variables, in order. -/
def primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

/-- The monomial `∏ xᵢ^{v_{pᵢ}(N)}` at the point `xs`. -/
def monN : List ℝ → List ℕ → ℕ → ℝ
  | x :: xs, p :: ps, N => x ^ (N.factorization p) * monN xs ps N
  | _, _, _ => 1

/-- The value of a packed polynomial at the point `xs` (the code `n` stands for the monomial
of `n + 1`). -/
def pv (xs : List ℝ) : PPoly → ℝ
  | [] => 0
  | t :: p => (t.1 : ℝ) * monN xs primes (t.2 + 1) + pv xs p

/-- The code of a product of monomials: `(a + 1)(b + 1) − 1`. -/
def mulCode (a b : ℕ) : ℕ := a * b + a + b

/-- Sum of two packed polynomials: merge of sorted term lists, like terms combined, zeros
dropped. -/
def mergeP (p : PPoly) : PPoly → PPoly :=
  List.rec (motive := fun _ => PPoly → PPoly) (fun q => q)
    (fun a p ih q => List.rec (motive := fun _ => PPoly) (a :: p)
      (fun b r ih₂ => bif Nat.beq a.2 b.2 then
          (bif isZero (a.1 + b.1) then ih r else (a.1 + b.1, a.2) :: ih r)
        else bif Nat.blt a.2 b.2 then a :: ih (b :: r) else b :: ih₂) q) p

/-- A term times a packed polynomial. -/
def mulTP (t : ℤ × ℕ) (p : PPoly) : PPoly :=
  List.rec (motive := fun _ => PPoly) [] (fun u _ ih => (t.1 * u.1, mulCode t.2 u.2) :: ih) p

/-- One round of pairwise merging. -/
def pairs : List PPoly → List PPoly
  | a :: b :: l => mergeP a b :: pairs l
  | l => l

/-- Balanced merging of a list of polynomials (`n` rounds, then a fold). -/
def collapse : ℕ → List PPoly → PPoly
  | 0, l => l.foldr mergeP []
  | _ + 1, [] => []
  | _ + 1, [a] => a
  | n + 1, a :: b :: l => collapse n (pairs (a :: b :: l))

/-- Product of packed polynomials (balanced merging of the partial products). -/
def mulP (p q : PPoly) : PPoly := collapse 64 (p.map fun t => mulTP t q)

/-- The canonical form of a packed polynomial (merge sort of its terms, like terms combined). -/
def canonP (p : PPoly) : PPoly := collapse 64 (p.map fun t => [t])

/-- The negative of a packed polynomial. -/
def negP (p : PPoly) : PPoly := p.map fun t => (-t.1, t.2)

/-- The constant polynomial `z`. -/
def cst (z : ℤ) : PPoly := bif isZero z then [] else [(z, 0)]

/-- `∏ fᵢ^{nᵢ}`. -/
def powP (p : PPoly) : ℕ → PPoly
  | 0 => [(1, 0)]
  | n + 1 => mulP p (powP p n)

/-- The denominator `∏ FSᵢ^{nsᵢ}`. -/
def denP : List PPoly → List ℕ → PPoly
  | f :: fs, n :: ns => mulP (powP f n) (denP fs ns)
  | _, _ => [(1, 0)]

/-- Pointwise sum of exponent lists (the shorter one padded with zeros). -/
def zadd : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => (a + b) :: zadd as bs
  | as, [] => as
  | [], bs => bs

/-- Pointwise maximum of exponent lists. -/
def zmax : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => max a b :: zmax as bs
  | as, [] => as
  | [], bs => bs

/-- Pointwise truncated difference of exponent lists. -/
def zsub : List ℕ → List ℕ → List ℕ
  | a :: as, b :: bs => (a - b) :: zsub as bs
  | as, [] => as
  | [], _ => []

/-- Boolean equality of packed polynomials. -/
def pBeq : PPoly → PPoly → Bool
  | a :: p, b :: q => intBeq a.1 b.1 && Nat.beq a.2 b.2 && pBeq p q
  | [], [] => true
  | _, _ => false

/-! ## Values -/

/-- The monomial of a product of nonzero codes is the product of the monomials. -/
@[tmio T, powerlib_foundation] theorem monN_mul (xs : List ℝ) (ps : List ℕ) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) : monN xs ps (a * b) = monN xs ps a * monN xs ps b := by
  induction xs generalizing ps with
  | nil => simp [monN]
  | cons x xs ih =>
    cases ps with
    | nil => simp [monN]
    | cons p ps =>
      simp only [monN, Nat.factorization_mul ha hb, Finsupp.add_apply, pow_add, ih]
      ring

@[tmio T, powerlib_foundation] theorem monN_mulCode (xs : List ℝ) (ps : List ℕ) (a b : ℕ) :
    monN xs ps (mulCode a b + 1) = monN xs ps (a + 1) * monN xs ps (b + 1) := by
  have h : mulCode a b + 1 = (a + 1) * (b + 1) := by unfold mulCode; ring
  rw [h, monN_mul xs ps (Nat.succ_ne_zero a) (Nat.succ_ne_zero b)]

@[tmio T, powerlib_foundation] theorem pBeq_eq {p q : PPoly} (h : pBeq p q = true) : p = q := by
  induction p generalizing q with
  | nil => cases q with
    | nil => rfl
    | cons b q => simp [pBeq] at h
  | cons a p ih => cases q with
    | nil => simp [pBeq] at h
    | cons b q =>
      simp only [pBeq, Bool.and_eq_true] at h
      rw [Prod.ext (intBeq_eq h.1.1) (Nat.eq_of_beq_eq_true h.1.2), ih h.2]

@[tmio T, powerlib_foundation] theorem pv_mergeP (xs : List ℝ) (p q : PPoly) :
    pv xs (mergeP p q) = pv xs p + pv xs q := by
  induction p generalizing q with
  | nil => show pv xs q = pv xs [] + pv xs q; simp [pv]
  | cons a p ih =>
    induction q with
    | nil => simp [mergeP, pv]
    | cons b q ihq =>
      have e : mergeP (a :: p) (b :: q) = bif Nat.beq a.2 b.2 then
          (bif isZero (a.1 + b.1) then mergeP p q else (a.1 + b.1, a.2) :: mergeP p q)
          else bif Nat.blt a.2 b.2 then a :: mergeP p (b :: q) else b :: mergeP (a :: p) q :=
        rfl
      rw [e]
      cases h1 : Nat.beq a.2 b.2
      · cases h2 : Nat.blt a.2 b.2
        · rw [Bool.cond_false, Bool.cond_false]
          simp only [pv] at ihq ⊢
          rw [ihq]; ring
        · rw [Bool.cond_false, Bool.cond_true]
          simp only [pv]
          rw [ih]; simp only [pv]; ring
      · have he := Nat.eq_of_beq_eq_true h1
        rw [Bool.cond_true]
        cases h2 : isZero (a.1 + b.1)
        · rw [Bool.cond_false]
          simp only [pv]
          rw [ih, he]; push_cast; ring
        · have hz : ((a.1 : ℝ) + b.1) = 0 := by exact_mod_cast isZero_eq h2
          rw [Bool.cond_true, ih]
          simp only [pv]
          rw [he]
          linear_combination -(monN xs primes (b.2 + 1)) * hz

@[tmio T, powerlib_foundation] theorem pv_mulTP (xs : List ℝ) (t : ℤ × ℕ) (p : PPoly) :
    pv xs (mulTP t p) = ((t.1 : ℝ) * monN xs primes (t.2 + 1)) * pv xs p := by
  induction p with
  | nil => show pv xs [] = _; simp [pv]
  | cons u p ih =>
    show pv xs ((t.1 * u.1, mulCode t.2 u.2) :: mulTP t p) = _
    simp only [pv, ih, monN_mulCode]; push_cast; ring

@[tmio T, powerlib_foundation] private theorem sum_pairs (xs : List ℝ) (l : List PPoly) :
    ((pairs l).map (pv xs)).sum = (l.map (pv xs)).sum := by
  induction l using pairs.induct with
  | case1 a b l ih =>
    simp only [pairs, List.map_cons, List.sum_cons, pv_mergeP, ih]; ring
  | case2 l h => rw [pairs.eq_def]; split <;> simp_all

@[tmio T, powerlib_foundation] private theorem pv_collapse (xs : List ℝ) (n : ℕ)
    (l : List PPoly) : pv xs (collapse n l) = (l.map (pv xs)).sum := by
  induction n generalizing l with
  | zero =>
    simp only [collapse]
    induction l with
    | nil => rfl
    | cons a l ih => simp [pv_mergeP, ih]
  | succ n ih =>
    match l with
    | [] => rfl
    | [a] => simp [collapse]
    | a :: b :: l => rw [collapse, ih, sum_pairs]

@[tmio T, powerlib_foundation] theorem pv_mulP (xs : List ℝ) (p q : PPoly) :
    pv xs (mulP p q) = pv xs p * pv xs q := by
  rw [mulP, pv_collapse]
  induction p with
  | nil => simp [pv]
  | cons t p ih => simp only [List.map_cons, List.sum_cons, pv_mulTP, ih, pv]; ring

/-- The canonical form has the same value. -/
@[tmio T, powerlib_foundation] theorem pv_canonP (xs : List ℝ) (p : PPoly) :
    pv xs (canonP p) = pv xs p := by
  rw [canonP, pv_collapse]
  induction p with
  | nil => simp [pv]
  | cons t p ih => simp only [List.map_cons, List.sum_cons, ih, pv]; ring

@[tmio T, powerlib_foundation] theorem pv_negP (xs : List ℝ) (p : PPoly) :
    pv xs (negP p) = -pv xs p := by
  induction p with
  | nil => simp [negP, pv]
  | cons t p ih =>
    simp only [negP, List.map_cons, pv] at ih ⊢
    rw [ih]; push_cast; ring

@[tmio T, powerlib_foundation] private theorem monN_one (xs : List ℝ) (ps : List ℕ) :
    monN xs ps 1 = 1 := by
  induction xs generalizing ps with
  | nil => simp [monN]
  | cons x xs ih => cases ps with
    | nil => simp [monN]
    | cons p ps => simp [monN, ih]

@[tmio T, powerlib_foundation] theorem pv_cst (xs : List ℝ) (z : ℤ) : pv xs (cst z) = z := by
  unfold cst
  cases h : isZero z
  · simp [pv, monN_one]
  · simp [pv, isZero_eq h]

/-- The constant polynomial `1`. -/
@[tmio T, powerlib_foundation] theorem pv_one (xs : List ℝ) : pv xs [(1, 0)] = 1 := by
  simp [pv, monN_one]

/-- The value of a power. -/
@[tmio T, powerlib_foundation] theorem pv_powP (xs : List ℝ) (p : PPoly) (n : ℕ) :
    pv xs (powP p n) = pv xs p ^ n := by
  induction n with
  | zero => exact pv_one xs
  | succ n ih => rw [powP, pv_mulP, ih]; ring

/-- The empty denominator. -/
@[tmio T, powerlib_foundation] theorem pv_denP_nil (xs : List ℝ) (FS : List PPoly) :
    pv xs (denP FS []) = 1 := by
  cases FS <;> exact pv_one xs

/-- The denominator factor by factor. -/
@[tmio T, powerlib_foundation] theorem pv_denP_cons (xs : List ℝ) (f : PPoly) (fs : List PPoly)
    (n : ℕ) (ns : List ℕ) :
    pv xs (denP (f :: fs) (n :: ns)) = pv xs f ^ n * pv xs (denP fs ns) := by
  rw [denP, pv_mulP, pv_powP]

/-- The denominator of a pointwise sum of exponent lists is the product of the denominators. -/
@[tmio T, powerlib_foundation] theorem pv_denP_zadd (xs : List ℝ) (FS : List PPoly)
    (a b : List ℕ) : pv xs (denP FS (zadd a b)) = pv xs (denP FS a) * pv xs (denP FS b) := by
  induction FS generalizing a b with
  | nil => simp [denP, pv_one]
  | cons f fs ih =>
    cases a with
    | nil => cases b <;> simp [zadd, pv_denP_nil]
    | cons a as =>
      cases b with
      | nil => simp [zadd, pv_denP_nil]
      | cons b bs => simp only [zadd, denP, pv_mulP, pv_powP, ih, pow_add]; ring

@[tmio T, powerlib_foundation] private theorem zmax_nil (a : List ℕ) : zmax a [] = a := by
  cases a <;> rfl

@[tmio T, powerlib_foundation] private theorem zmax_eq (a b : List ℕ) :
    zmax a b = zadd a (zsub (zmax a b) a) := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil =>
      have h := ih []
      rw [zmax_nil] at h ⊢
      show x :: xs = (x + (x - x)) :: zadd xs (zsub xs xs)
      rw [← h, Nat.sub_self, Nat.add_zero]
    | cons y ys =>
      show max x y :: zmax xs ys = (x + (max x y - x)) :: zadd xs (zsub (zmax xs ys) xs)
      rw [← ih ys]; congr 1; omega

@[tmio T, powerlib_foundation] private theorem zmax_eq' (a b : List ℕ) :
    zmax a b = zadd b (zsub (zmax a b) b) := by
  have h : zmax a b = zmax b a := by
    induction a generalizing b with
    | nil => cases b <;> rfl
    | cons x xs ih => cases b with
      | nil => rfl
      | cons y ys => simp only [zmax, ih ys, max_comm]
  rw [h]; exact zmax_eq b a

/-- The denominators are nonzero when every factor is. -/
@[tmio T, powerlib_foundation] theorem denP_ne {xs : List ℝ} {FS : List PPoly}
    (hF : ∀ f ∈ FS, pv xs f ≠ 0) (ns : List ℕ) : pv xs (denP FS ns) ≠ 0 := by
  induction FS generalizing ns with
  | nil => show pv xs [(1, 0)] ≠ 0; rw [pv_one]; exact one_ne_zero
  | cons f fs ih =>
    cases ns with
    | nil => rw [pv_denP_nil]; exact one_ne_zero
    | cons n ns =>
      rw [denP, pv_mulP, pv_powP]
      exact mul_ne_zero (pow_ne_zero _ (hF f List.mem_cons_self))
        (ih (fun g hg => hF g (List.mem_cons_of_mem _ hg)) ns)

/-! ## Translation from exponent lists -/

/-- `∏ pᵢ^{kᵢ}` for the exponent list `ks`. -/
def codeOf : List ℕ → List ℕ → ℕ
  | p :: ps, k :: ks => p ^ k * codeOf ps ks
  | _, _ => 1

/-- The packed form of a polynomial with exponent lists (`SparsePolyCertificate.Poly`). -/
def encode (q : Poly) : PPoly := q.map fun t => (t.1, codeOf primes t.2 - 1)

@[tmio T, powerlib_foundation] private theorem codeOf_pos (ps ks : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) : 0 < codeOf ps ks := by
  induction ps generalizing ks with
  | nil => simp [codeOf]
  | cons p ps ih =>
    cases ks with
    | nil => simp [codeOf]
    | cons k ks =>
      simp only [codeOf]
      exact Nat.mul_pos (pow_pos (hp p List.mem_cons_self).pos _)
        (ih ks fun q hq => hp q (List.mem_cons_of_mem _ hq))

@[tmio T, powerlib_foundation] private theorem codeOf_fact (ps ks : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) (q : ℕ) (hq : q ∉ ps) : (codeOf ps ks).factorization q = 0 := by
  induction ps generalizing ks with
  | nil => simp [codeOf]
  | cons p ps ih =>
    cases ks with
    | nil => simp [codeOf]
    | cons k ks =>
      have hpp := hp p List.mem_cons_self
      have hps : ∀ r ∈ ps, r.Prime := fun r hr => hp r (List.mem_cons_of_mem _ hr)
      simp only [codeOf]
      rw [Nat.factorization_mul (pow_ne_zero _ hpp.ne_zero) (codeOf_pos ps ks hps).ne',
        Finsupp.add_apply, Nat.factorization_pow, hpp.factorization, ih ks hps
          (fun h => hq (List.mem_cons_of_mem _ h))]
      have : p ≠ q := fun h => hq (h ▸ List.mem_cons_self)
      simp [this]

@[tmio T, powerlib_foundation] private theorem monN_pow_mul (xs : List ℝ) (ps : List ℕ)
    {p : ℕ} (hp : p.Prime) (k : ℕ) {N : ℕ} (hN : N ≠ 0) (hn : p ∉ ps) :
    monN xs ps (p ^ k * N) = monN xs ps N := by
  induction xs generalizing ps with
  | nil => simp [monN]
  | cons x xs ih =>
    cases ps with
    | nil => simp [monN]
    | cons q qs =>
      have hqp : p ≠ q := fun h => hn (h ▸ List.mem_cons_self)
      simp only [monN]
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hN, Finsupp.add_apply,
        Nat.factorization_pow, hp.factorization, ih qs (fun h => hn (List.mem_cons_of_mem _ h))]
      simp [hqp]

@[tmio T, powerlib_foundation] private theorem monN_codeOf (xs : List ℝ) (ps ks : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) (hd : ps.Nodup) (hk : ks.length ≤ ps.length) :
    monN xs ps (codeOf ps ks) = evalMon xs ks := by
  induction ps generalizing xs ks with
  | nil =>
    cases ks with
    | nil => cases xs <;> simp [monN, evalMon]
    | cons k ks => simp at hk
  | cons p ps ih =>
    have hpp := hp p List.mem_cons_self
    have hps : ∀ r ∈ ps, r.Prime := fun r hr => hp r (List.mem_cons_of_mem _ hr)
    have hnd := List.nodup_cons.1 hd
    cases ks with
    | nil => cases xs <;> simp [codeOf, monN_one, evalMon]
    | cons k ks =>
      cases xs with
      | nil => simp [monN, evalMon]
      | cons x xs =>
        have hc := codeOf_pos ps ks hps
        simp only [codeOf, monN, evalMon]
        rw [monN_pow_mul xs ps hpp k hc.ne' hnd.1, ih xs ks hps hnd.2 (by simpa using hk),
          Nat.factorization_mul (pow_ne_zero _ hpp.ne_zero) hc.ne', Finsupp.add_apply,
          Nat.factorization_pow, hpp.factorization, codeOf_fact ps ks hps p hnd.1]
        simp

/-- **Translation**: a polynomial with exponent lists of length `≤ 12` has the same value as its
packed form. -/
@[tmio T, powerlib_foundation] theorem pv_encode (xs : List ℝ) (q : Poly)
    (hq : ∀ t ∈ q, t.2.length ≤ 12) : pv xs (encode q) = eval xs q := by
  have hp : ∀ p ∈ primes, p.Prime := by
    intro p hp; simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  have hd : primes.Nodup := by decide
  induction q with
  | nil => rfl
  | cons t q ih =>
    simp only [encode, List.map_cons, pv] at ih ⊢
    rw [Nat.sub_add_cancel (codeOf_pos _ _ hp), monN_codeOf xs primes t.2 hp hd
      (by simpa [primes] using hq t List.mem_cons_self),
      ih fun u hu => hq u (List.mem_cons_of_mem _ hu)]
    rfl

@[tmio T, powerlib_foundation] private theorem monN_codeOf_len (xs : List ℝ) (ps ks : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) (hd : ps.Nodup) (hx : xs.length ≤ ps.length) :
    monN xs ps (codeOf ps ks) = evalMon xs ks := by
  induction ps generalizing xs ks with
  | nil =>
    cases xs with
    | nil => cases ks <;> simp [monN, evalMon]
    | cons x xs => simp at hx
  | cons p ps ih =>
    have hpp := hp p List.mem_cons_self
    have hps : ∀ r ∈ ps, r.Prime := fun r hr => hp r (List.mem_cons_of_mem _ hr)
    have hnd := List.nodup_cons.1 hd
    cases xs with
    | nil => cases ks <;> simp [monN, evalMon]
    | cons x xs =>
      cases ks with
      | nil => simp [codeOf, monN_one, evalMon]
      | cons k ks =>
        have hc := codeOf_pos ps ks hps
        simp only [codeOf, monN, evalMon]
        rw [monN_pow_mul xs ps hpp k hc.ne' hnd.1, ih xs ks hps hnd.2 (by simpa using hx),
          Nat.factorization_mul (pow_ne_zero _ hpp.ne_zero) hc.ne', Finsupp.add_apply,
          Nat.factorization_pow, hpp.factorization, codeOf_fact ps ks hps p hnd.1]
        simp

/-- **Translation at a point of at most 12 coordinates**: a polynomial with exponent lists has
the same value as its packed form. -/
@[tmio T, powerlib_foundation] theorem pv_encode_len (xs : List ℝ) (hx : xs.length ≤ 12)
    (q : Poly) : pv xs (encode q) = eval xs q := by
  have hp : ∀ p ∈ primes, p.Prime := by
    intro p hp; simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  have hd : primes.Nodup := by decide
  induction q with
  | nil => rfl
  | cons t q ih =>
    simp only [encode, List.map_cons, pv] at ih ⊢
    rw [Nat.sub_add_cancel (codeOf_pos _ _ hp), monN_codeOf_len xs primes t.2 hp hd
      (by simpa [primes] using hx), ih]
    rfl

/-! ## Closed forms of complex expressions -/

/-- A closed form `(r + j i)/(c ∏ FSᵢ^{nsᵢ})` (`c > 0`). -/
structure CForm where
  /-- The integer part of the denominator. -/
  c : ℕ
  /-- The exponents of the factors in the denominator. -/
  ns : List ℕ
  /-- The real part of the numerator. -/
  r : PPoly
  /-- The imaginary part of the numerator. -/
  j : PPoly

/-- Complex expressions over atoms (indices into an environment). -/
inductive CE where
  /-- The atom with this index. -/
  | atom (i : ℕ)
  /-- An integer. -/
  | int (z : ℤ)
  /-- A sum. -/
  | add (a b : CE)
  /-- A difference. -/
  | sub (a b : CE)
  /-- A product. -/
  | mul (a b : CE)
  /-- A negative. -/
  | neg (a : CE)
  /-- A complex conjugate. -/
  | conj (a : CE)
  /-- A real part. -/
  | re (a : CE)
  /-- An imaginary part. -/
  | im (a : CE)
  /-- The product with `i`. -/
  | mulI (a : CE)
  /-- The quotient by the positive integer `n + 1`. -/
  | divS (n : ℕ) (a : CE)

/-- The value of an expression in the environment `env` (atoms out of range are `0`). -/
def CE.eval (env : List ℂ) : CE → ℂ
  | .atom i => env.getD i 0
  | .int z => (z : ℂ)
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env
  | .neg a => -a.eval env
  | .conj a => star (a.eval env)
  | .re a => ((a.eval env).re : ℂ)
  | .im a => ((a.eval env).im : ℂ)
  | .mulI a => I * a.eval env
  | .divS n a => a.eval env / ((n + 1 : ℕ) : ℂ)

/-- The closed form of a sum (common denominator, no cancellation). -/
def fAdd (FS : List PPoly) (a b : CForm) : CForm :=
  ⟨a.c * b.c, zmax a.ns b.ns,
    mergeP (mulP (mulP (cst b.c) (denP FS (zsub (zmax a.ns b.ns) a.ns))) a.r)
      (mulP (mulP (cst a.c) (denP FS (zsub (zmax a.ns b.ns) b.ns))) b.r),
    mergeP (mulP (mulP (cst b.c) (denP FS (zsub (zmax a.ns b.ns) a.ns))) a.j)
      (mulP (mulP (cst a.c) (denP FS (zsub (zmax a.ns b.ns) b.ns))) b.j)⟩

/-- The closed form of a negative. -/
def fNeg (a : CForm) : CForm := ⟨a.c, a.ns, negP a.r, negP a.j⟩

/-- The closed form of a product. -/
def fMul (a b : CForm) : CForm :=
  ⟨a.c * b.c, zadd a.ns b.ns, mergeP (mulP a.r b.r) (negP (mulP a.j b.j)),
    mergeP (mulP a.r b.j) (mulP a.j b.r)⟩

/-- The closed form of a conjugate. -/
def fConj (a : CForm) : CForm := ⟨a.c, a.ns, a.r, negP a.j⟩

/-- The closed form of a real part. -/
def fRe (a : CForm) : CForm := ⟨a.c, a.ns, a.r, []⟩

/-- The closed form of an imaginary part. -/
def fIm (a : CForm) : CForm := ⟨a.c, a.ns, a.j, []⟩

/-- The closed form of a product with `i`. -/
def fMulI (a : CForm) : CForm := ⟨a.c, a.ns, negP a.j, a.r⟩

/-- The closed form of a quotient by `n + 1`. -/
def fDivS (n : ℕ) (a : CForm) : CForm := ⟨a.c * (n + 1), a.ns, a.r, a.j⟩

/-- The closed form of an expression from the closed forms `envF` of its atoms. -/
def form (FS : List PPoly) (envF : List CForm) : CE → CForm
  | .atom i => envF.getD i ⟨1, [], [], []⟩
  | .int z => ⟨1, [], cst z, []⟩
  | .add a b => fAdd FS (form FS envF a) (form FS envF b)
  | .sub a b => fAdd FS (form FS envF a) (fNeg (form FS envF b))
  | .mul a b => fMul (form FS envF a) (form FS envF b)
  | .neg a => fNeg (form FS envF a)
  | .conj a => fConj (form FS envF a)
  | .re a => fRe (form FS envF a)
  | .im a => fIm (form FS envF a)
  | .mulI a => fMulI (form FS envF a)
  | .divS n a => fDivS n (form FS envF a)

/-- The check that a closed form `G` of a number equals the closed form `(c, ns, R, J)`:
both numerators brought to the common denominator `∏ FSᵢ^{max}` agree. -/
def matchF (FS : List PPoly) (G : CForm) (c : ℕ) (ns : List ℕ) (R J : PPoly) : Bool :=
  Nat.blt 0 c &&
    pBeq (mulP (mulP (cst c) (denP FS (zsub (zmax G.ns ns) G.ns))) G.r)
      (mulP (mulP (cst G.c) (denP FS (zsub (zmax G.ns ns) ns))) R) &&
    pBeq (mulP (mulP (cst c) (denP FS (zsub (zmax G.ns ns) G.ns))) G.j)
      (mulP (mulP (cst G.c) (denP FS (zsub (zmax G.ns ns) ns))) J)

/-- The check of a closed form of an inverse: `r² + j² = κ ∏ FSᵢ^{msᵢ}` and the closed form
`(κ, ms, c D r, −c D j)` matches `(c', ns, R, J)`. -/
def checkInv (FS : List PPoly) (G : CForm) (κ : ℕ) (ms : List ℕ) (c : ℕ) (ns : List ℕ)
    (R J : PPoly) : Bool :=
  Nat.blt 0 κ && pBeq (mergeP (mulP G.r G.r) (mulP G.j G.j)) (mulP (cst κ) (denP FS ms)) &&
    matchF FS ⟨κ, ms, mulP (mulP (cst G.c) (denP FS G.ns)) G.r,
      negP (mulP (mulP (cst G.c) (denP FS G.ns)) G.j)⟩ c ns R J

section sound

variable {FS : List PPoly} {L : List ℝ}

@[tmio T, powerlib_foundation] private theorem den_zmax (FS : List PPoly) (L : List ℝ)
    (a b : List ℕ) : pv L (denP FS (zmax a b)) =
      pv L (denP FS a) * pv L (denP FS (zsub (zmax a b) a)) := by
  conv_lhs => rw [zmax_eq a b]
  rw [pv_denP_zadd]

@[tmio T, powerlib_foundation] private theorem den_zmax' (FS : List PPoly) (L : List ℝ)
    (a b : List ℕ) : pv L (denP FS (zmax a b)) =
      pv L (denP FS b) * pv L (denP FS (zsub (zmax a b) b)) := by
  conv_lhs => rw [zmax_eq' a b]
  rw [pv_denP_zadd]

@[tmio T, powerlib_foundation] private theorem rep_add {X Y : ℂ} {a b : CForm}
    (ha : X * ((a.c : ℂ) * (pv L (denP FS a.ns) : ℂ)) = (pv L a.r : ℂ) + (pv L a.j : ℂ) * I)
    (hb : Y * ((b.c : ℂ) * (pv L (denP FS b.ns) : ℂ)) = (pv L b.r : ℂ) + (pv L b.j : ℂ) * I) :
    (X + Y) * (((fAdd FS a b).c : ℂ) * (pv L (denP FS (fAdd FS a b).ns) : ℂ)) =
      (pv L (fAdd FS a b).r : ℂ) + (pv L (fAdd FS a b).j : ℂ) * I := by
  have h1 := congrArg (fun x : ℝ => (x : ℂ)) (den_zmax FS L a.ns b.ns)
  have h2 := congrArg (fun x : ℝ => (x : ℂ)) (den_zmax' FS L a.ns b.ns)
  simp only [fAdd, pv_mergeP, pv_mulP, pv_cst, Complex.ofReal_mul, Complex.ofReal_add,
    Int.cast_natCast, Nat.cast_mul] at h1 h2 ⊢
  linear_combination ((b.c : ℂ) * (pv L (denP FS (zsub (zmax a.ns b.ns) a.ns)) : ℂ)) * ha +
    ((a.c : ℂ) * (pv L (denP FS (zsub (zmax a.ns b.ns) b.ns)) : ℂ)) * hb +
    (X * a.c * b.c) * h1 + (Y * a.c * b.c) * h2

@[tmio T, powerlib_foundation] private theorem rep_mul {X Y : ℂ} {a b : CForm}
    (ha : X * ((a.c : ℂ) * (pv L (denP FS a.ns) : ℂ)) = (pv L a.r : ℂ) + (pv L a.j : ℂ) * I)
    (hb : Y * ((b.c : ℂ) * (pv L (denP FS b.ns) : ℂ)) = (pv L b.r : ℂ) + (pv L b.j : ℂ) * I) :
    (X * Y) * (((fMul a b).c : ℂ) * (pv L (denP FS (fMul a b).ns) : ℂ)) =
      (pv L (fMul a b).r : ℂ) + (pv L (fMul a b).j : ℂ) * I := by
  simp only [fMul, pv_mergeP, pv_mulP, pv_negP, pv_denP_zadd, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_neg, Nat.cast_mul]
  linear_combination (Y * b.c * (pv L (denP FS b.ns) : ℂ)) * ha +
    ((pv L a.r : ℂ) + (pv L a.j : ℂ) * I) * hb + ((pv L a.j : ℂ) * (pv L b.j : ℂ)) * I_sq

@[tmio T, powerlib_foundation] private theorem rep_neg {X : ℂ} {a : CForm}
    (ha : X * ((a.c : ℂ) * (pv L (denP FS a.ns) : ℂ)) = (pv L a.r : ℂ) + (pv L a.j : ℂ) * I) :
    (-X) * (((fNeg a).c : ℂ) * (pv L (denP FS (fNeg a).ns) : ℂ)) =
      (pv L (fNeg a).r : ℂ) + (pv L (fNeg a).j : ℂ) * I := by
  simp only [fNeg, pv_negP, Complex.ofReal_neg]
  linear_combination -ha

@[tmio T, powerlib_foundation] private theorem rep_conj {X : ℂ} {a : CForm}
    (ha : X * ((a.c : ℂ) * (pv L (denP FS a.ns) : ℂ)) = (pv L a.r : ℂ) + (pv L a.j : ℂ) * I) :
    star X * (((fConj a).c : ℂ) * (pv L (denP FS (fConj a).ns) : ℂ)) =
      (pv L (fConj a).r : ℂ) + (pv L (fConj a).j : ℂ) * I := by
  have h := congrArg (starRingEnd ℂ) ha
  simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_natCast] at h
  simp only [fConj, pv_negP, Complex.ofReal_neg, Complex.star_def]
  linear_combination h

@[tmio T, powerlib_foundation] private theorem rep_re {X : ℂ} {a : CForm}
    (ha : X * ((a.c : ℂ) * (pv L (denP FS a.ns) : ℂ)) = (pv L a.r : ℂ) + (pv L a.j : ℂ) * I) :
    ((X.re : ℝ) : ℂ) * (((fRe a).c : ℂ) * (pv L (denP FS (fRe a).ns) : ℂ)) =
      (pv L (fRe a).r : ℂ) + (pv L (fRe a).j : ℂ) * I := by
  have h := congrArg Complex.re ha
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im, Complex.mul_im] at h
  simp only [fRe, pv]
  push_cast
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  norm_num at h ⊢
  exact_mod_cast h

@[tmio T, powerlib_foundation] private theorem rep_im {X : ℂ} {a : CForm}
    (ha : X * ((a.c : ℂ) * (pv L (denP FS a.ns) : ℂ)) = (pv L a.r : ℂ) + (pv L a.j : ℂ) * I) :
    ((X.im : ℝ) : ℂ) * (((fIm a).c : ℂ) * (pv L (denP FS (fIm a).ns) : ℂ)) =
      (pv L (fIm a).r : ℂ) + (pv L (fIm a).j : ℂ) * I := by
  have h := congrArg Complex.im ha
  simp only [Complex.mul_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im, Complex.mul_im] at h
  simp only [fIm, pv]
  push_cast
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  norm_num at h ⊢
  exact_mod_cast h

@[tmio T, powerlib_foundation] private theorem rep_mulI {X : ℂ} {a : CForm}
    (ha : X * ((a.c : ℂ) * (pv L (denP FS a.ns) : ℂ)) = (pv L a.r : ℂ) + (pv L a.j : ℂ) * I) :
    (I * X) * (((fMulI a).c : ℂ) * (pv L (denP FS (fMulI a).ns) : ℂ)) =
      (pv L (fMulI a).r : ℂ) + (pv L (fMulI a).j : ℂ) * I := by
  simp only [fMulI, pv_negP, Complex.ofReal_neg]
  linear_combination I * ha + (pv L a.j : ℂ) * I_sq

@[tmio T, powerlib_foundation] private theorem rep_divS {X : ℂ} {a : CForm} (n : ℕ)
    (ha : X * ((a.c : ℂ) * (pv L (denP FS a.ns) : ℂ)) = (pv L a.r : ℂ) + (pv L a.j : ℂ) * I) :
    (X / ((n + 1 : ℕ) : ℂ)) * (((fDivS n a).c : ℂ) * (pv L (denP FS (fDivS n a).ns) : ℂ)) =
      (pv L (fDivS n a).r : ℂ) + (pv L (fDivS n a).j : ℂ) * I := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [fDivS, Nat.cast_mul]
  rw [← ha]
  field_simp

@[tmio T, powerlib_foundation] private theorem forall₂_getD {α β : Type*} {R : α → β → Prop}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) (d₁ : α) (d₂ : β) (hd : R d₁ d₂)
    (i : ℕ) : R (l₁.getD i d₁) (l₂.getD i d₂) := by
  induction h generalizing i with
  | nil => simpa using hd
  | cons hab _ ih => cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i

/-- **Soundness of closed forms**: from closed forms of the atoms, `form` is a closed form of the
expression. -/
@[tmio T, powerlib_foundation] theorem form_sound (FS : List PPoly) (L : List ℝ)
    (env : List ℂ) (envF : List CForm)
    (henv : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv L (denP FS F.ns) : ℂ)) =
      (pv L F.r : ℂ) + (pv L F.j : ℂ) * I ∧ 0 < F.c) env envF) (e : CE) :
    e.eval env * (((form FS envF e).c : ℂ) * (pv L (denP FS (form FS envF e).ns) : ℂ)) =
      (pv L (form FS envF e).r : ℂ) + (pv L (form FS envF e).j : ℂ) * I ∧
      0 < (form FS envF e).c := by
  induction e with
  | atom i =>
    exact forall₂_getD henv 0 ⟨1, [], [], []⟩ (by simp [pv]) i
  | int z =>
    refine ⟨?_, Nat.one_pos⟩
    simp only [CE.eval, form, pv_cst, pv_denP_nil, pv]
    push_cast; ring
  | add a b iha ihb =>
    exact ⟨rep_add iha.1 ihb.1, Nat.mul_pos iha.2 ihb.2⟩
  | sub a b iha ihb =>
    refine ⟨?_, Nat.mul_pos iha.2 ihb.2⟩
    rw [CE.eval, sub_eq_add_neg]
    exact rep_add iha.1 (rep_neg ihb.1)
  | mul a b iha ihb =>
    exact ⟨rep_mul iha.1 ihb.1, Nat.mul_pos iha.2 ihb.2⟩
  | neg a iha => exact ⟨rep_neg iha.1, iha.2⟩
  | conj a iha => exact ⟨rep_conj iha.1, iha.2⟩
  | re a iha => exact ⟨rep_re iha.1, iha.2⟩
  | im a iha => exact ⟨rep_im iha.1, iha.2⟩
  | mulI a iha => exact ⟨rep_mulI iha.1, iha.2⟩
  | divS n a iha => exact ⟨rep_divS n iha.1, Nat.mul_pos iha.2 (Nat.succ_pos n)⟩

/-- **Matching closed forms**: a closed form `G` and a Boolean check give the closed form
`(c, ns, R, J)`. -/
@[tmio T, powerlib_foundation] theorem match_sound (hF : ∀ f ∈ FS, pv L f ≠ 0) {Y : ℂ}
    {G : CForm}
    (hY : Y * ((G.c : ℂ) * (pv L (denP FS G.ns) : ℂ)) = (pv L G.r : ℂ) + (pv L G.j : ℂ) * I)
    (hG : 0 < G.c) {c : ℕ} {ns : List ℕ} {R J : PPoly} (h : matchF FS G c ns R J = true) :
    Y * ((c : ℂ) * (pv L (denP FS ns) : ℂ)) = (pv L R : ℂ) + (pv L J : ℂ) * I := by
  simp only [matchF, Bool.and_eq_true] at h
  obtain ⟨⟨-, hr⟩, hj⟩ := h
  have hr' := congrArg (fun p => ((pv L p : ℝ) : ℂ)) (pBeq_eq hr)
  have hj' := congrArg (fun p => ((pv L p : ℝ) : ℂ)) (pBeq_eq hj)
  have h1 := congrArg (fun x : ℝ => (x : ℂ)) (den_zmax FS L G.ns ns)
  have h2 := congrArg (fun x : ℝ => (x : ℂ)) (den_zmax' FS L G.ns ns)
  simp only [pv_mulP, pv_cst, Complex.ofReal_mul, Int.cast_natCast,
    Complex.ofReal_natCast] at hr' hj' h1 h2
  have hb : ((G.c : ℂ) * (pv L (denP FS (zsub (zmax G.ns ns) ns)) : ℂ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hG.ne') (by exact_mod_cast denP_ne hF _)
  apply mul_right_cancel₀ hb
  linear_combination ((c : ℂ) * (pv L (denP FS (zsub (zmax G.ns ns) G.ns)) : ℂ)) * hY -
    (Y * G.c * c) * h2 + (Y * G.c * c) * h1 + hr' + I * hj'

/-- **A closed-form step**: if `Y` is the value of `e` over atoms with closed forms `envF`, the
kernel check `matchF (form e) c ns R J` gives the closed form `(c, ns, R, J)` of `Y`. -/
@[tmio T, powerlib_foundation] theorem step (FS : List PPoly) (L : List ℝ)
    (hF : ∀ f ∈ FS, pv L f ≠ 0) (env : List ℂ) (envF : List CForm)
    (henv : List.Forall₂ (fun X F => X * ((F.c : ℂ) * (pv L (denP FS F.ns) : ℂ)) =
      (pv L F.r : ℂ) + (pv L F.j : ℂ) * I ∧ 0 < F.c) env envF) (e : CE) {Y : ℂ}
    (hY : Y = e.eval env) {c : ℕ} {ns : List ℕ} {R J : PPoly}
    (h : matchF FS (form FS envF e) c ns R J = true) :
    Y * ((c : ℂ) * (pv L (denP FS ns) : ℂ)) = (pv L R : ℂ) + (pv L J : ℂ) * I := by
  obtain ⟨h1, h2⟩ := form_sound FS L env envF henv e
  rw [hY]
  exact match_sound hF h1 h2 h

/-- **A closed-form inverse**: from a closed form `(c, ns, r, j)` of `X` with
`r² + j² = κ ∏ FSᵢ^{msᵢ}`, the kernel check `checkInv` gives a closed form of `X⁻¹`. -/
@[tmio T, powerlib_foundation] theorem step_inv (FS : List PPoly) (L : List ℝ)
    (hF : ∀ f ∈ FS, pv L f ≠ 0) {X : ℂ} {G : CForm}
    (hX : X * ((G.c : ℂ) * (pv L (denP FS G.ns) : ℂ)) = (pv L G.r : ℂ) + (pv L G.j : ℂ) * I)
    {κ : ℕ} {ms : List ℕ} {c : ℕ} {ns : List ℕ} {R J : PPoly}
    (h : checkInv FS G κ ms c ns R J = true) :
    X⁻¹ * ((c : ℂ) * (pv L (denP FS ns) : ℂ)) = (pv L R : ℂ) + (pv L J : ℂ) * I := by
  simp only [checkInv, Bool.and_eq_true] at h
  obtain ⟨⟨hκ, hq⟩, hm⟩ := h
  have hκ' : 0 < κ := Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_of_ble_eq_true hκ)
  have hq' := congrArg (fun p => pv L p) (pBeq_eq hq)
  simp only [pv_mergeP, pv_mulP, pv_cst, Int.cast_natCast] at hq'
  have hQ : (pv L G.r) * (pv L G.r) + (pv L G.j) * (pv L G.j) ≠ 0 := by
    rw [hq']; exact mul_ne_zero (by exact_mod_cast hκ'.ne') (denP_ne hF _)
  have hX0 : X ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hX
    have hre := congrArg Complex.re hX
    have him := congrArg Complex.im hX
    simp at hre him
    exact hQ (by rw [← hre, ← him]; ring)
  refine match_sound hF (G := ⟨κ, ms, mulP (mulP (cst G.c) (denP FS G.ns)) G.r,
    negP (mulP (mulP (cst G.c) (denP FS G.ns)) G.j)⟩) ?_ hκ' hm
  simp only [pv_mulP, pv_cst, pv_negP, Int.cast_natCast, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_natCast]
  have hq2 := congrArg (fun x : ℝ => (x : ℂ)) hq'
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast] at hq2
  have key : X * ((G.c : ℂ) * (pv L (denP FS G.ns) : ℂ) * (pv L G.r : ℂ) +
      -((G.c : ℂ) * (pv L (denP FS G.ns) : ℂ) * (pv L G.j : ℂ)) * I) =
      (κ : ℂ) * (pv L (denP FS ms) : ℂ) := by
    linear_combination ((pv L G.r : ℂ) - (pv L G.j : ℂ) * I) * hX + hq2 -
      ((pv L G.j : ℂ) * (pv L G.j : ℂ)) * I_sq
  rw [← key, ← mul_assoc, inv_mul_cancel₀ hX0, one_mul]

/-- The closed form of a real number. -/
@[tmio T, powerlib_foundation] theorem real_form {x : ℝ} {c : ℕ} {ns : List ℕ} {R : PPoly}
    (h : x * ((c : ℝ) * pv L (denP FS ns)) = pv L R) :
    (x : ℂ) * ((c : ℂ) * (pv L (denP FS ns) : ℂ)) = (pv L R : ℂ) + (pv L [] : ℂ) * I := by
  simp only [pv, Complex.ofReal_zero, zero_mul, add_zero]
  exact_mod_cast h

/-- A real number from a closed form with zero imaginary part. -/
@[tmio T, powerlib_foundation] theorem real_of_form (hF : ∀ f ∈ FS, pv L f ≠ 0) {x : ℝ}
    {c : ℕ} {ns : List ℕ} {R : PPoly} (hc : 0 < c)
    (h : (x : ℂ) * ((c : ℂ) * (pv L (denP FS ns) : ℂ)) = (pv L R : ℂ) + (pv L [] : ℂ) * I) :
    x = pv L R / ((c : ℝ) * pv L (denP FS ns)) := by
  have hd : (c : ℝ) * pv L (denP FS ns) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hc.ne') (denP_ne hF _)
  rw [eq_div_iff hd]
  simp only [pv, Complex.ofReal_zero, zero_mul, add_zero] at h
  exact_mod_cast h

end sound

end powerlib.Dynamics.SparseComplexForm
