import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Lean.Meta.Sym.Arith.ToExpr
import theorem.Attributes

/-! # Kernel-checked multivariate polynomial identities by reflection (foundation)

A polynomial identity `lhs = rhs` with integer coefficients, in any commutative ring and in any
atoms, holds when the normal form of `lhs − rhs` is empty. The normal form is computed by an
executable function on sparse polynomials, so the identity is decided by the kernel
(`decide +kernel`) instead of `ring`, whose proof terms and checking time grow with every
intermediate normalization step; the soundness of the normal form is proved once
(`eq_of_check`). The tactic `poly_rfl` reifies the goal and runs the check.

Scope.
* Generic: any commutative ring `α`; expressions are the ring expressions
  `Lean.Grind.CommRing.Expr` of Lean core (numerals, variables, `+`, `−`, `·`, negation,
  powers with literal exponents), read in `α` by Lean's `Expr.denote`; at most `1024` atoms.
  Exact identities only, no inequality, no division (a quotient is an atom).
* Data: a sparse polynomial is a list of (monomial code, integer coefficient); the monomial
  `∏ xᵢ^{eᵢ}` is the code `∏ pᵢ^{eᵢ}` (`pᵢ` the `i`-th prime), so a product of monomials is a
  product of natural numbers (computed by the kernel's arbitrary-precision arithmetic) and the
  value of a code is read through the `pᵢ`-adic valuations. The operations are written with the
  recursors, and every chain of reduction steps that produces no constructor passes through the
  constant `tick`, so that the kernel's recursion depth stays bounded.
* Performance (measured, sanity information): the identity `(x₁ + … + x₈ + 1)⁷ = ` its expansion
  (6435 terms, balanced sum) is checked by the kernel in about 30 s; the expansion of the
  Bilharz determinant `Δ₈` of a complex quintic with polynomial coefficients (2922 terms) in
  about 40 s.

Source: the reflection pattern of `theorem/Dynamics/PolyCertificate.lean` (univariate) and
`theorem/Linear/VerifiedSynthesis.lean` (an executable check whose soundness is proved once); the
ring expressions and their denotation are those of Lean core's `grind` ring solver
(`Init/Grind/Ring/CommSolver.lean`); Gödel's prime-power encoding of exponent vectors.

Results.
* Monomial codes: `primes`, `code`, `mval` (the value `∏_{i<n} xᵢ^{v_{pᵢ}(m)}`); `mval_one`,
  `mval_mul` (multiplicative on nonzero codes), `mval_code` (the code of `xᵢ` is read as `xᵢ`).
* Sparse polynomials (`SPoly`) and their value `eval`: `merge` (sum of ordered lists),
  `scale`, `pairs`, `sumRounds`, `sum`, `mul`, `pow`, `const`, `sgn`, the flattening `toTerms`
  and the normal form `toSPoly`; `eval_merge`, `eval_scale`, `eval_sum`, `eval_mul`, `eval_pow`,
  `eval_const`, `eval_sgn`, `evalSum_toTerms`, **`eval_toSPoly`** (the normal form has the value
  of the expression), and the nonvanishing of the codes (`Pos`, `pos_*`, `allPos_toTerms`).
* The check `check` (variables below `n ≤ 1024`, empty normal form of `a − b`) and
  **`eq_of_check`**: a passed check proves `a.denote ctx = b.denote ctx` in every commutative
  ring.
* The tactic `poly_rfl`: reification of `lhs = rhs` over its atoms and `decide +kernel` on
  `check`.

Family and connection conclusions.
* None: static algebra, a proof device for polynomial identities of model statements.
-/

namespace powerlib.Dynamics.PolyIdentity
open Lean.Grind.CommRing (Expr Context)
/-! ## Monomial codes -/

/-- The first 1024 primes: the monomial `∏ xᵢ^{eᵢ}` is the code `∏ pᵢ^{eᵢ}`. -/
def primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
    197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
    311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
    431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
    557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
    661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
    809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929,
    937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039,
    1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151,
    1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259,
    1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373,
    1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483,
    1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583,
    1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697,
    1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811,
    1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933,
    1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053,
    2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153,
    2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287,
    2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389,
    2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531,
    2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659,
    2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741,
    2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857,
    2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999,
    3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121,
    3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257,
    3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371,
    3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511,
    3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613,
    3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727,
    3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853,
    3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989,
    4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099,
    4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231,
    4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357,
    4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493,
    4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637,
    4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751,
    4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903,
    4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003,
    5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119,
    5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279,
    5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417,
    5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521,
    5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657,
    5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791,
    5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881,
    5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053,
    6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197,
    6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301,
    6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421,
    6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571,
    6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703,
    6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833,
    6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967,
    6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103,
    7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237,
    7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411,
    7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537,
    7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643,
    7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759,
    7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919,
    7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081,
    8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161]

/-- The code of the variable `xᵢ`: the `i`-th prime (`1` beyond the list). -/
def code (i : ℕ) : ℕ := primes.getD i 1

/-! ## Sparse polynomials -/

noncomputable section

/-- A sparse polynomial with integer coefficients: a list of (monomial code, coefficient),
ordered by increasing code. The operations below are written with the recursors (no fuel, no
matcher) so that the kernel evaluates them directly. -/
abbrev SPoly := List (ℕ × ℤ)

/-- The identity, as a separate constant: a chain of reduction steps that produces no constructor
(a run of cancellations, a long traversal) passes through it at every step, so that the kernel
returns to its outer reduction loop and its recursion depth stays bounded. -/
def tick {β : Sort _} (b : β) : β := b

/-- Merge of two sparse polynomials ordered by increasing code: equal codes are added and zero
sums dropped (nested structural recursion: the outer recursion on `p` supplies `merge p'`, the
inner one on `q` supplies `merge (a :: p') q'`). -/
def merge : SPoly → SPoly → SPoly :=
  @List.rec (ℕ × ℤ) (fun _ => SPoly → SPoly) (fun q => q) fun a p ihp =>
    @List.rec (ℕ × ℤ) (fun _ => SPoly) (a :: p) fun b q ihq =>
      Bool.rec
        (Bool.rec (b :: ihq) (a :: ihp (b :: q)) (Nat.blt a.1 b.1))
        (Bool.rec ((a.1, Int.add a.2 b.2) :: ihp q) (tick (ihp q)) (Int.beq' (Int.add a.2 b.2) 0))
        (Nat.beq a.1 b.1)

/-- Product with the term `c · x^m`. -/
def scale (m : ℕ) (c : ℤ) : SPoly → SPoly :=
  @List.rec (ℕ × ℤ) (fun _ => SPoly) [] fun t _ ih => (Nat.mul m t.1, Int.mul c t.2) :: ih

/-- One round of pairwise sums, `[p₁ + p₂, p₃ + p₄, …]`, with the pending unpaired element as the
second argument. -/
def pairs : List SPoly → Option SPoly → List SPoly :=
  @List.rec SPoly (fun _ => Option SPoly → List SPoly)
    (fun o => @Option.rec SPoly (fun _ => List SPoly) [] (fun p => [p]) o)
    (fun q _ ih o => @Option.rec SPoly (fun _ => List SPoly) (ih (some q))
      (fun p => merge p q :: ih none) o)

/-- `k` rounds of pairwise sums, then the sum of what is left. -/
def sumRounds : ℕ → List SPoly → SPoly :=
  @Nat.rec (fun _ => List SPoly → SPoly) (fun l => l.foldr merge [])
    (fun _ ih l => @List.rec SPoly (fun _ => SPoly) []
      (fun p l' _ => @List.rec SPoly (fun _ => SPoly) p (fun _ _ _ => tick (ih (pairs l none))) l')
      l)

/-- The sum of a list of sparse polynomials (`64` rounds of pairwise sums). -/
def sum (l : List SPoly) : SPoly := sumRounds 64 l

/-- Is the first list at most as long as the second? (Simultaneous traversal.) -/
def shorter : SPoly → SPoly → Bool :=
  @List.rec (ℕ × ℤ) (fun _ => SPoly → Bool) (fun _ => true) fun _ _ ih q =>
    @List.rec (ℕ × ℤ) (fun _ => Bool) false (fun _ q' _ => tick (ih q')) q

/-- The scaled copies `t · q`, `t` a term of `p`. -/
def scaled (q : SPoly) : SPoly → List SPoly :=
  @List.rec (ℕ × ℤ) (fun _ => List SPoly) [] fun t _ ih => scale t.1 t.2 q :: ih

/-- Product: the sum of the scaled copies of the longer factor by the terms of the shorter. -/
def mul (p q : SPoly) : SPoly :=
  Bool.rec (sum (scaled q p)) (sum (scaled p q)) (shorter q p)

/-- Power. -/
def pow (p : SPoly) (k : ℕ) : SPoly :=
  @Nat.rec (fun _ => SPoly) [(1, 1)] (fun _ ih => mul ih p) k

/-- A constant. -/
def const (k : ℤ) : SPoly := Bool.rec [(1, k)] [] (Int.beq' k 0)

/-- The sign `−1` (if `s`) applied to a polynomial. -/
def sgn (s : Bool) (p : SPoly) : SPoly := Bool.rec p (scale 1 (-1) p) s

/-- The summands of `±e` (sign `s`), prepended to `acc`: sums and differences are flattened,
every other node is normalized (products and powers of normalized factors). -/
def toTerms (e : Expr) : Bool → List SPoly → List SPoly :=
  @Expr.rec (fun _ => Bool → List SPoly → List SPoly)
    (fun k s acc => sgn s (const k) :: acc)
    (fun k s acc => sgn s (const k) :: acc)
    (fun k s acc => sgn s (const k) :: acc)
    (fun i s acc => sgn s [(code i, 1)] :: acc)
    (fun _ ih s acc => tick (ih (!s) acc))
    (fun _ _ iha ihb s acc => tick (iha s (ihb s acc)))
    (fun _ _ iha ihb s acc => tick (iha s (ihb (!s) acc)))
    (fun _ _ iha ihb s acc => sgn s (mul (sum (iha false [])) (sum (ihb false []))) :: acc)
    (fun _ k ih s acc => sgn s (pow (sum (ih false [])) k) :: acc)
    e

/-- The normal form of a ring expression. -/
def toSPoly (e : Expr) : SPoly := sum (toTerms e false [])

/-- `varsLtK n e k`: every variable index of `e` is below `n`, and `k` (continuation form). -/
def varsLtK (n : ℕ) (e : Expr) : Bool → Bool :=
  @Expr.rec (fun _ => Bool → Bool) (fun _ k => k) (fun _ k => k) (fun _ k => k)
    (fun i k => Bool.rec false (tick k) (Nat.blt i n)) (fun _ ih k => tick (ih k))
    (fun _ _ iha ihb k => tick (iha (ihb k))) (fun _ _ iha ihb k => tick (iha (ihb k)))
    (fun _ _ iha ihb k => tick (iha (ihb k))) (fun _ _ ih k => tick (ih k)) e

/-- Every variable index is below `n`. -/
def varsLt (n : ℕ) (e : Expr) : Bool := varsLtK n e true

/-- The check: `n` at most the number of codes (`1024`), all variable indices below `n`, and the
normal form of `a − b` is empty. -/
def check (n : ℕ) (a b : Expr) : Bool :=
  Nat.ble n primes.length && varsLt n a && varsLt n b && (toSPoly (.sub a b)).isEmpty

end

/-! ## Soundness -/

section Soundness

variable {α : Type*} [CommRing α]

/-- The value of a monomial code: `∏_{i < n} xᵢ^{v_{pᵢ}(m)}`. -/
noncomputable def mval (ctx : Context α) (n m : ℕ) : α :=
  ∏ i ∈ Finset.range n, ctx.get i ^ padicValNat (code i) m

/-- The value of a sparse polynomial. -/
noncomputable def eval (ctx : Context α) (n : ℕ) (p : SPoly) : α :=
  (p.map fun t => (t.2 : α) * mval ctx n t.1).sum

/-- No `d` with `2 ≤ d < k` and `d < p` divides `p` (trial division, for the kernel). -/
def noSmallDivisor (p : ℕ) (k : ℕ) : Bool :=
  @Nat.rec (fun _ => Bool) true
    (fun d ih => ih && (Nat.blt d 2 || Nat.ble p d || !Nat.beq (p % d) 0)) k

/-- The list is strictly increasing and above `b` (for the kernel). -/
def increasingFrom : ℕ → List ℕ → Bool :=
  fun b l => @List.rec ℕ (fun _ => ℕ → Bool) (fun _ => true)
    (fun a _ ih b => Nat.blt b a && ih a) l b

/-- `p` is a prime below `91²` with no divisor in `[2, 91)`. -/
def primeCheck (p : ℕ) : Bool := Nat.ble 2 p && Nat.blt p 8281 && noSmallDivisor p 91

@[tmio T, powerlib_foundation] private theorem noSmallDivisor_spec {p k : ℕ}
    (h : noSmallDivisor p k = true) : ∀ d, d < k → 2 ≤ d → d < p → ¬ d ∣ p := by
  induction k with
  | zero => intro d hd; omega
  | succ k ih =>
    have h' : (noSmallDivisor p k && (Nat.blt k 2 || Nat.ble p k || !Nat.beq (p % k) 0)) =
      true := h
    rw [Bool.and_eq_true] at h'
    intro d hd h2 hdp hdvd
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd | rfl
    · exact ih h'.1 d hd h2 hdp hdvd
    · have h2' := h'.2
      simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, Bool.not_eq_true'] at h2'
      rcases h2' with (h2' | h2') | h2'
      · omega
      · omega
      · rw [Nat.mod_eq_zero_of_dvd hdvd] at h2'
        exact absurd h2' (by decide)

@[tmio T, powerlib_foundation] private theorem prime_of_primeCheck {p : ℕ}
    (h : primeCheck p = true) : p.Prime := by
  simp only [primeCheck, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨h2, hlt⟩, hs⟩ := h
  by_contra hp
  have hm := Nat.minFac_sq_le_self (by omega) hp
  have hm2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hm91 : p.minFac < 91 := by
    by_contra hc
    have : 91 * 91 ≤ p.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have hlt' : p.minFac < p := lt_of_le_of_ne (Nat.minFac_le (by omega))
    fun he => hp (Nat.prime_def_minFac.mpr ⟨h2, he⟩)
  exact noSmallDivisor_spec hs _ hm91 hm2 hlt' (Nat.minFac_dvd p)

@[tmio T, powerlib_foundation] private theorem primes_prime : ∀ p ∈ primes, p.Prime := by
  have h : primes.all primeCheck = true := by decide +kernel
  intro p hp
  exact prime_of_primeCheck (List.all_eq_true.mp h p hp)

@[tmio T, powerlib_foundation] private theorem nodup_of_increasingFrom {b : ℕ} {l : List ℕ}
    (h : increasingFrom b l = true) : (∀ x ∈ l, b < x) ∧ l.Nodup := by
  induction l generalizing b with
  | nil => exact ⟨fun _ hx => by simp at hx, List.nodup_nil⟩
  | cons a l ih =>
    have h' : (Nat.blt b a && increasingFrom a l) = true := h
    rw [Bool.and_eq_true, Nat.blt_eq] at h'
    obtain ⟨hl, hn⟩ := ih h'.2
    refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨fun ha => absurd (hl a ha) (lt_irrefl a), hn⟩⟩
    rcases List.mem_cons.mp hx with rfl | hx
    exacts [h'.1, h'.1.trans (hl x hx)]

@[tmio T, powerlib_foundation] private theorem primes_nodup : primes.Nodup :=
  (nodup_of_increasingFrom (b := 0) (by decide +kernel)).2

@[tmio T, powerlib_foundation] private theorem code_prime {i : ℕ} (hi : i < primes.length) :
    (code i).Prime := by
  rw [code, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact primes_prime _ (List.getElem_mem hi)

@[tmio T, powerlib_foundation] theorem code_ne_zero (i : ℕ) : code i ≠ 0 := by
  rw [code]
  by_cases hi : i < primes.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact (primes_prime _ (List.getElem_mem hi)).ne_zero
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi), Option.getD_none]
    exact one_ne_zero

@[tmio T, powerlib_foundation] private theorem code_inj {i j : ℕ} (hi : i < primes.length)
    (hj : j < primes.length) (h : code i = code j) : i = j := by
  rw [code, code, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at h
  exact (List.Nodup.getElem_inj_iff primes_nodup).mp h

@[tmio T, powerlib_foundation] theorem mval_one (ctx : Context α) (n : ℕ) : mval ctx n 1 = 1 := by
  simp [mval]

@[tmio T, powerlib_foundation] theorem mval_mul (ctx : Context α) {n a b : ℕ}
    (hn : n ≤ primes.length) (ha : a ≠ 0) (hb : b ≠ 0) :
    mval ctx n (a * b) = mval ctx n a * mval ctx n b := by
  rw [mval, mval, mval, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have : Fact (code i).Prime := ⟨code_prime (lt_of_lt_of_le (Finset.mem_range.mp hi) hn)⟩
  rw [padicValNat.mul ha hb, pow_add]

@[tmio T, powerlib_foundation] theorem mval_code (ctx : Context α) {n i : ℕ}
    (hn : n ≤ primes.length) (hi : i < n) : mval ctx n (code i) = ctx.get i := by
  rw [mval, Finset.prod_eq_single i]
  · have : Fact (code i).Prime := ⟨code_prime (lt_of_lt_of_le hi hn)⟩
    rw [padicValNat_self, pow_one]
  · intro j hj hji
    have hj' := lt_of_lt_of_le (Finset.mem_range.mp hj) hn
    have : Fact (code i).Prime := ⟨code_prime (lt_of_lt_of_le hi hn)⟩
    have : Fact (code j).Prime := ⟨code_prime hj'⟩
    rw [padicValNat_primes (fun h => hji (code_inj hj' (lt_of_lt_of_le hi hn) h)), pow_zero]
  · intro h; exact absurd (Finset.mem_range.mpr hi) h

@[tmio T, powerlib_foundation] theorem eval_nil (ctx : Context α) (n : ℕ) : eval ctx n [] = 0 :=
  rfl

@[tmio T, powerlib_foundation] theorem eval_cons (ctx : Context α) (n m : ℕ) (c : ℤ)
    (p : SPoly) : eval ctx n ((m, c) :: p) = c * mval ctx n m + eval ctx n p := by
  simp [eval]

/-- Every monomial code of the polynomial is nonzero. -/
def Pos (p : SPoly) : Prop := ∀ t ∈ p, t.1 ≠ 0

@[tmio T, powerlib_foundation] theorem pos_nil : Pos [] := fun _ h => by simp at h

@[tmio T, powerlib_foundation] theorem pos_cons {m : ℕ} {c : ℤ} {p : SPoly}
    (hm : m ≠ 0) (hp : Pos p) : Pos ((m, c) :: p) := fun t ht => by
  rcases List.mem_cons.mp ht with rfl | ht
  exacts [hm, hp t ht]

@[tmio T, powerlib_foundation] private theorem pos_tail {a : ℕ × ℤ} {p : SPoly}
    (h : Pos (a :: p)) : Pos p := fun t ht => h t (List.mem_cons_of_mem _ ht)

@[tmio T, powerlib_foundation] private theorem merge_cons_cons (a b : ℕ × ℤ) (p q : SPoly) :
    merge (a :: p) (b :: q) =
      Bool.rec (Bool.rec (b :: merge (a :: p) q) (a :: merge p (b :: q)) (Nat.blt a.1 b.1))
        (Bool.rec ((a.1, Int.add a.2 b.2) :: merge p q) (merge p q)
          (Int.beq' (Int.add a.2 b.2) 0)) (Nat.beq a.1 b.1) := rfl

@[tmio T, powerlib_foundation] theorem eval_merge (ctx : Context α) (n : ℕ) (p q : SPoly) :
    eval ctx n (merge p q) = eval ctx n p + eval ctx n q := by
  induction p generalizing q with
  | nil => exact (zero_add _).symm
  | cons a p ihp =>
    obtain ⟨m, c⟩ := a
    induction q with
    | nil => exact (add_zero _).symm
    | cons b q ihq =>
      obtain ⟨k, d⟩ := b
      rw [merge_cons_cons]
      cases hmk : Nat.beq m k
      · cases Nat.blt m k
        · simp only [eval_cons, ihq]; ring
        · simp only [eval_cons, ihp]; ring
      · have hmk' : m = k := Nat.eq_of_beq_eq_true hmk
        subst hmk'
        cases hs : Int.beq' (Int.add c d) 0
        · simp only [eval_cons, ihp, Int.add_def]; push_cast; ring
        · have h0 : c + d = 0 := by rw [← Int.add_def]; exact (Int.beq'_eq _ _).mp hs
          have : (c : α) + d = 0 := by exact_mod_cast congrArg (Int.cast (R := α)) h0
          simp only [eval_cons, ihp]
          linear_combination (-mval ctx n m) * this

@[tmio T, powerlib_foundation] theorem pos_merge {p q : SPoly} (hp : Pos p) (hq : Pos q) :
    Pos (merge p q) := by
  induction p generalizing q with
  | nil => exact hq
  | cons a p ihp =>
    obtain ⟨m, c⟩ := a
    induction q with
    | nil => exact hp
    | cons b q ihq =>
      obtain ⟨k, d⟩ := b
      have hm : m ≠ 0 := hp _ List.mem_cons_self
      have hk : k ≠ 0 := hq _ List.mem_cons_self
      rw [merge_cons_cons]
      cases Nat.beq m k
      · cases Nat.blt m k
        · exact pos_cons hk (ihq (pos_tail hq))
        · exact pos_cons hm (ihp (pos_tail hp) hq)
      · cases Int.beq' (Int.add c d) 0
        · exact pos_cons hm (ihp (pos_tail hp) (pos_tail hq))
        · exact ihp (pos_tail hp) (pos_tail hq)

@[tmio T, powerlib_foundation] theorem eval_scale (ctx : Context α) {n m : ℕ} (c : ℤ)
    {q : SPoly} (hn : n ≤ primes.length) (hm : m ≠ 0) (hq : Pos q) :
    eval ctx n (scale m c q) = c * mval ctx n m * eval ctx n q := by
  induction q with
  | nil => exact (mul_zero _).symm
  | cons t q ih =>
    obtain ⟨k, d⟩ := t
    have hk : k ≠ 0 := hq _ List.mem_cons_self
    show eval ctx n ((Nat.mul m k, Int.mul c d) :: scale m c q) = _
    rw [eval_cons, eval_cons, ih (pos_tail hq), Nat.mul_eq, Int.mul_def, mval_mul ctx hn hm hk]
    push_cast; ring

@[tmio T, powerlib_foundation] theorem pos_scale {m : ℕ} (c : ℤ) {q : SPoly} (hm : m ≠ 0)
    (hq : Pos q) : Pos (scale m c q) := by
  induction q with
  | nil => exact pos_nil
  | cons t q ih =>
    obtain ⟨k, d⟩ := t
    exact pos_cons (mul_ne_zero hm (hq _ List.mem_cons_self)) (ih (pos_tail hq))

/-- The value of a list of sparse polynomials: the sum of their values. -/
noncomputable def evalSum (ctx : Context α) (n : ℕ) (l : List SPoly) : α :=
  (l.map (eval ctx n)).sum

/-- Every polynomial of the list has nonzero codes. -/
def AllPos (l : List SPoly) : Prop := ∀ p ∈ l, Pos p

@[tmio T, powerlib_foundation] private theorem evalSum_cons (ctx : Context α) (n : ℕ)
    (p : SPoly) (l : List SPoly) : evalSum ctx n (p :: l) = eval ctx n p + evalSum ctx n l := by
  simp [evalSum]

@[tmio T, powerlib_foundation] private theorem allPos_cons {p : SPoly} {l : List SPoly}
    (hp : Pos p) (hl : AllPos l) : AllPos (p :: l) := fun r hr => by
  rcases List.mem_cons.mp hr with rfl | hr
  exacts [hp, hl r hr]

@[tmio T, powerlib_foundation] private theorem allPos_tail {p : SPoly} {l : List SPoly}
    (h : AllPos (p :: l)) : AllPos l := fun r hr => h r (List.mem_cons_of_mem _ hr)

@[tmio T, powerlib_foundation] private theorem evalSum_pairs (ctx : Context α) (n : ℕ)
    (l : List SPoly) (o : Option SPoly) :
    evalSum ctx n (pairs l o) = o.elim 0 (eval ctx n) + evalSum ctx n l := by
  induction l generalizing o with
  | nil => cases o <;> simp [pairs, evalSum]
  | cons q l ih =>
    cases o with
    | none => show evalSum ctx n (pairs l (some q)) = _; rw [ih, evalSum_cons]; simp
    | some p =>
      show evalSum ctx n (merge p q :: pairs l none) = _
      rw [evalSum_cons, ih, eval_merge, evalSum_cons]; simp; ring

@[tmio T, powerlib_foundation] private theorem allPos_pairs {l : List SPoly} {o : Option SPoly}
    (hl : AllPos l) (ho : ∀ p, o = some p → Pos p) : AllPos (pairs l o) := by
  induction l generalizing o with
  | nil =>
    cases o with
    | none => exact fun _ h => by simp [pairs] at h
    | some p => exact allPos_cons (ho p rfl) (fun _ h => by simp at h)
  | cons q l ih =>
    cases o with
    | none => exact ih (allPos_tail hl) (fun p h => by cases h; exact hl q (by simp))
    | some p =>
      exact allPos_cons (pos_merge (ho p rfl) (hl q (by simp)))
        (ih (allPos_tail hl) (fun _ h => by cases h))

@[tmio T, powerlib_foundation] private theorem eval_foldr (ctx : Context α) (n : ℕ)
    (l : List SPoly) : eval ctx n (l.foldr merge []) = evalSum ctx n l := by
  induction l with
  | nil => rfl
  | cons r l ih => rw [List.foldr_cons, eval_merge, ih, evalSum_cons]

@[tmio T, powerlib_foundation] private theorem pos_foldr {l : List SPoly} (h : AllPos l) :
    Pos (l.foldr merge []) := by
  induction l with
  | nil => exact pos_nil
  | cons r l ih => exact pos_merge (h r (by simp)) (ih (allPos_tail h))

@[tmio T, powerlib_foundation] theorem eval_sumRounds (ctx : Context α) (n k : ℕ)
    (l : List SPoly) : eval ctx n (sumRounds k l) = evalSum ctx n l := by
  induction k generalizing l with
  | zero => exact eval_foldr ctx n l
  | succ k ih =>
    match l with
    | [] => rfl
    | [p] => simp [sumRounds, evalSum]
    | p :: q :: l =>
      show eval ctx n (sumRounds k (pairs (p :: q :: l) none)) = _
      rw [ih, evalSum_pairs]; simp

@[tmio T, powerlib_foundation] theorem pos_sumRounds {k : ℕ} {l : List SPoly} (h : AllPos l) :
    Pos (sumRounds k l) := by
  induction k generalizing l with
  | zero => exact pos_foldr h
  | succ k ih =>
    match l with
    | [] => exact pos_nil
    | [p] => exact h p (by simp)
    | p :: q :: l =>
      show Pos (sumRounds k (pairs (p :: q :: l) none))
      exact ih (allPos_pairs h (fun _ h => by cases h))

@[tmio T, powerlib_foundation] theorem eval_sum (ctx : Context α) (n : ℕ) (l : List SPoly) :
    eval ctx n (sum l) = evalSum ctx n l :=
  eval_sumRounds ctx n _ l

@[tmio T, powerlib_foundation] theorem pos_sum {l : List SPoly} (h : AllPos l) : Pos (sum l) :=
  pos_sumRounds h

@[tmio T, powerlib_foundation] private theorem evalSum_scaled (ctx : Context α) {n : ℕ}
    (hn : n ≤ primes.length) {p q : SPoly} (hp : Pos p) (hq : Pos q) :
    evalSum ctx n (scaled q p) = eval ctx n p * eval ctx n q := by
  induction p with
  | nil => exact (zero_mul _).symm
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    show evalSum ctx n (scale m c q :: scaled q p) = _
    rw [evalSum_cons, ih (pos_tail hp), eval_scale ctx c hn (hp _ List.mem_cons_self) hq,
      eval_cons]
    ring

@[tmio T, powerlib_foundation] private theorem allPos_scaled {p q : SPoly} (hp : Pos p)
    (hq : Pos q) : AllPos (scaled q p) := by
  induction p with
  | nil => exact fun _ h => by simp [scaled] at h
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    exact allPos_cons (pos_scale c (hp _ List.mem_cons_self) hq) (ih (pos_tail hp))

@[tmio T, powerlib_foundation] theorem eval_mul (ctx : Context α) {n : ℕ}
    (hn : n ≤ primes.length) {p q : SPoly} (hp : Pos p) (hq : Pos q) :
    eval ctx n (mul p q) = eval ctx n p * eval ctx n q := by
  unfold mul
  cases shorter q p
  · show eval ctx n (sum (scaled q p)) = _
    rw [eval_sum, evalSum_scaled ctx hn hp hq]
  · show eval ctx n (sum (scaled p q)) = _
    rw [eval_sum, evalSum_scaled ctx hn hq hp, mul_comm]

@[tmio T, powerlib_foundation] theorem pos_mul {p q : SPoly} (hp : Pos p) (hq : Pos q) :
    Pos (mul p q) := by
  unfold mul
  cases shorter q p
  exacts [pos_sum (allPos_scaled hp hq), pos_sum (allPos_scaled hq hp)]

@[tmio T, powerlib_foundation] theorem pos_pow {p : SPoly} (hp : Pos p) (k : ℕ) :
    Pos (pow p k) := by
  induction k with
  | zero => exact pos_cons one_ne_zero pos_nil
  | succ k ih => exact pos_mul ih hp

@[tmio T, powerlib_foundation] theorem eval_pow (ctx : Context α) {n : ℕ}
    (hn : n ≤ primes.length) {p : SPoly} (hp : Pos p) (k : ℕ) :
    eval ctx n (pow p k) = eval ctx n p ^ k := by
  induction k with
  | zero => show eval ctx n [(1, 1)] = _; simp [eval_cons, eval_nil, mval_one]
  | succ k ih =>
    show eval ctx n (mul (pow p k) p) = _
    rw [eval_mul ctx hn (pos_pow hp k) hp, ih, pow_succ]

@[tmio T, powerlib_foundation] theorem eval_const (ctx : Context α) (n : ℕ) (k : ℤ) :
    eval ctx n (const k) = k := by
  unfold const
  cases h : Int.beq' k 0
  · show eval ctx n [(1, k)] = _; simp [eval_cons, eval_nil, mval_one]
  · show eval ctx n [] = _; rw [(Int.beq'_eq _ _).mp h]; simp [eval_nil]

@[tmio T, powerlib_foundation] theorem pos_const (k : ℤ) : Pos (const k) := by
  unfold const
  cases Int.beq' k 0
  exacts [pos_cons one_ne_zero pos_nil, pos_nil]

@[tmio T, powerlib_foundation] theorem eval_sgn (ctx : Context α) {n : ℕ}
    (hn : n ≤ primes.length) (s : Bool) {p : SPoly} (hp : Pos p) :
    eval ctx n (sgn s p) = (if s then -1 else 1) * eval ctx n p := by
  cases s
  · show eval ctx n p = _; simp
  · show eval ctx n (scale 1 (-1) p) = _
    rw [eval_scale ctx _ hn one_ne_zero hp, mval_one]; simp

@[tmio T, powerlib_foundation] theorem pos_sgn (s : Bool) {p : SPoly} (hp : Pos p) :
    Pos (sgn s p) := by
  cases s
  exacts [hp, pos_scale _ one_ne_zero hp]

@[tmio T, powerlib_foundation] private theorem denote_neg (ctx : Context α) (a : Expr) :
    (Expr.neg a).denote ctx = -a.denote ctx := rfl

@[tmio T, powerlib_foundation] private theorem denote_add (ctx : Context α) (a b : Expr) :
    (Expr.add a b).denote ctx = a.denote ctx + b.denote ctx := rfl

@[tmio T, powerlib_foundation] private theorem denote_sub (ctx : Context α) (a b : Expr) :
    (Expr.sub a b).denote ctx = a.denote ctx - b.denote ctx := rfl

@[tmio T, powerlib_foundation] private theorem denote_mul (ctx : Context α) (a b : Expr) :
    (Expr.mul a b).denote ctx = a.denote ctx * b.denote ctx := rfl

@[tmio T, powerlib_foundation] private theorem denote_pow (ctx : Context α) (a : Expr) (k : ℕ) :
    (Expr.pow a k).denote ctx = a.denote ctx ^ k := rfl

@[tmio T, powerlib_foundation] private theorem denote_var (ctx : Context α) (i : ℕ) :
    (Expr.var i).denote ctx = ctx.get i := rfl

@[tmio T, powerlib_foundation] private theorem varsLtK_eq (n : ℕ) (e : Expr) (k : Bool) :
    varsLtK n e k = (varsLt n e && k) := by
  unfold varsLt
  induction e generalizing k with
  | var i =>
    show Bool.rec false (tick k) (Nat.blt i n) = (Bool.rec false (tick true) (Nat.blt i n) && k)
    cases Nat.blt i n <;> rfl
  | neg a ih => exact ih k
  | pow a _ ih => exact ih k
  | add a b iha ihb =>
    show varsLtK n a (varsLtK n b k) = (varsLtK n a (varsLtK n b true) && k)
    rw [iha, ihb, iha (varsLtK n b true), ihb, Bool.and_true, Bool.and_assoc]
  | sub a b iha ihb =>
    show varsLtK n a (varsLtK n b k) = (varsLtK n a (varsLtK n b true) && k)
    rw [iha, ihb, iha (varsLtK n b true), ihb, Bool.and_true, Bool.and_assoc]
  | mul a b iha ihb =>
    show varsLtK n a (varsLtK n b k) = (varsLtK n a (varsLtK n b true) && k)
    rw [iha, ihb, iha (varsLtK n b true), ihb, Bool.and_true, Bool.and_assoc]
  | num _ => exact (Bool.true_and k).symm
  | natCast _ => exact (Bool.true_and k).symm
  | intCast _ => exact (Bool.true_and k).symm

@[tmio T, powerlib_foundation] private theorem varsLt_bin {n : ℕ} {a b : Expr}
    {f : Expr → Expr → Expr} (hf : ∀ k, varsLtK n (f a b) k = varsLtK n a (varsLtK n b k))
    (h : varsLt n (f a b) = true) : varsLt n a = true ∧ varsLt n b = true := by
  rw [varsLt, hf, varsLtK_eq] at h
  exact Bool.and_eq_true _ _ ▸ h

@[tmio T, powerlib_foundation] theorem allPos_toTerms (e : Expr) (s : Bool) {acc : List SPoly}
    (hacc : AllPos acc) : AllPos (toTerms e s acc) := by
  have nil : AllPos [] := fun _ h => by simp at h
  induction e generalizing s acc with
  | add a b iha ihb => exact iha _ (ihb _ hacc)
  | sub a b iha ihb => exact iha _ (ihb _ hacc)
  | neg a ih => exact ih _ hacc
  | mul a b iha ihb =>
    exact allPos_cons (pos_sgn s (pos_mul (pos_sum (iha false nil)) (pos_sum (ihb false nil))))
      hacc
  | pow a k ih => exact allPos_cons (pos_sgn s (pos_pow (pos_sum (ih false nil)) k)) hacc
  | var i => exact allPos_cons (pos_sgn s (pos_cons (code_ne_zero i) pos_nil)) hacc
  | num k => exact allPos_cons (pos_sgn s (pos_const k)) hacc
  | natCast k => exact allPos_cons (pos_sgn s (pos_const k)) hacc
  | intCast k => exact allPos_cons (pos_sgn s (pos_const k)) hacc

@[tmio T, powerlib_foundation] theorem evalSum_toTerms (ctx : Context α) {n : ℕ}
    (hn : n ≤ primes.length) (e : Expr) (s : Bool) (acc : List SPoly) (hacc : AllPos acc)
    (he : varsLt n e = true) :
    evalSum ctx n (toTerms e s acc) =
      (if s then -1 else 1) * e.denote ctx + evalSum ctx n acc := by
  have nil : AllPos [] := fun _ h => by simp at h
  have e0 : evalSum ctx n ([] : List SPoly) = 0 := rfl
  induction e generalizing s acc with
  | add a b iha ihb =>
    have he' := varsLt_bin (f := Expr.add) (fun _ => rfl) he
    show evalSum ctx n (toTerms a s (toTerms b s acc)) = _
    rw [iha s _ (allPos_toTerms b s hacc) he'.1, ihb s acc hacc he'.2, denote_add]
    ring
  | sub a b iha ihb =>
    have he' := varsLt_bin (f := Expr.sub) (fun _ => rfl) he
    show evalSum ctx n (toTerms a s (toTerms b (!s) acc)) = _
    rw [iha s _ (allPos_toTerms _ _ hacc) he'.1, ihb _ acc hacc he'.2, denote_sub]
    cases s <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> ring
  | neg a ih =>
    show evalSum ctx n (toTerms a (!s) acc) = _
    rw [ih _ acc hacc he, denote_neg]
    cases s <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> ring
  | mul a b iha ihb =>
    have he' := varsLt_bin (f := Expr.mul) (fun _ => rfl) he
    have ha := allPos_toTerms a false nil
    have hb := allPos_toTerms b false nil
    show evalSum ctx n
      (sgn s (mul (sum (toTerms a false [])) (sum (toTerms b false []))) :: acc) = _
    rw [evalSum_cons, eval_sgn ctx hn s (pos_mul (pos_sum ha) (pos_sum hb)),
      eval_mul ctx hn (pos_sum ha) (pos_sum hb), eval_sum, eval_sum, iha false [] nil he'.1,
      ihb false [] nil he'.2, denote_mul, e0]
    simp
  | pow a k ih =>
    have ha := allPos_toTerms a false nil
    show evalSum ctx n (sgn s (pow (sum (toTerms a false [])) k) :: acc) = _
    rw [evalSum_cons, eval_sgn ctx hn s (pos_pow (pos_sum ha) k),
      eval_pow ctx hn (pos_sum ha), eval_sum, ih false [] nil he, denote_pow, e0]
    simp
  | var i =>
    have hi : i < n := by
      have he' : Bool.rec false (tick true) (Nat.blt i n) = true := he
      cases h : Nat.blt i n
      · rw [h] at he'; exact absurd he' Bool.false_ne_true
      · exact Nat.blt_eq.mp h
    show evalSum ctx n (sgn s [(code i, 1)] :: acc) = _
    rw [evalSum_cons, eval_sgn ctx hn s (pos_cons (code_ne_zero i) pos_nil), eval_cons, eval_nil,
      mval_code ctx hn hi, denote_var]
    simp
  | num k =>
    show evalSum ctx n (sgn s (const k) :: acc) = _
    rw [evalSum_cons, eval_sgn ctx hn s (pos_const k), eval_const,
      show (Expr.num k).denote ctx = (k : α) from Lean.Grind.CommRing.denoteInt_eq k]
  | natCast k =>
    show evalSum ctx n (sgn s (const k) :: acc) = _
    rw [evalSum_cons, eval_sgn ctx hn s (pos_const k), eval_const,
      show (Expr.natCast k).denote ctx = (k : α) from rfl, Int.cast_natCast]
  | intCast k =>
    show evalSum ctx n (sgn s (const k) :: acc) = _
    rw [evalSum_cons, eval_sgn ctx hn s (pos_const k), eval_const]
    rfl

@[tmio T, powerlib_foundation] theorem eval_toSPoly (ctx : Context α) {n : ℕ}
    (hn : n ≤ primes.length) (e : Expr) (he : varsLt n e = true) :
    eval ctx n (toSPoly e) = e.denote ctx := by
  rw [toSPoly, eval_sum, evalSum_toTerms ctx hn e false [] (fun _ h => by simp at h) he]
  simp [evalSum]

/-- **Soundness of the check**: a passed check proves the identity in every commutative ring. -/
@[tmio T, powerlib_foundation] theorem eq_of_check (ctx : Context α) (n : ℕ) (a b : Expr)
    (h : check n a b = true) : a.denote ctx = b.denote ctx := by
  simp only [check, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨hn, ha⟩, hb⟩, h0⟩ := h
  have hn' : n ≤ primes.length := Nat.ble_eq.mp hn
  have hab : varsLt n (.sub a b) = true := by
    show varsLtK n a (varsLtK n b true) = true
    rw [varsLtK_eq, show varsLtK n b true = varsLt n b from rfl, ha, hb]; rfl
  have h1 := eval_toSPoly ctx hn' (.sub a b) hab
  rw [h0, eval_nil, denote_sub] at h1
  exact (sub_eq_zero.mp h1.symm)

end Soundness

/-! ## The tactic -/

section Tactic
open Lean Meta Elab Tactic

/-- Reification of a ring expression into `Lean.Grind.CommRing.Expr` over the atoms `as`. -/
partial def reify (α : Lean.Expr) (e : Lean.Expr) :
    StateT (Array Lean.Expr) MetaM Lean.Grind.CommRing.Expr := do
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[t, _, _, _, a, b]) => if t == α then bin .add a b else atom e
  | (``HSub.hSub, #[t, _, _, _, a, b]) => if t == α then bin .sub a b else atom e
  | (``HMul.hMul, #[t, _, _, _, a, b]) => if t == α then bin .mul a b else atom e
  | (``Neg.neg, #[t, _, a]) => if t == α then return .neg (← reify α a) else atom e
  | (``HPow.hPow, #[t, _, _, _, a, n]) =>
    match (← instantiateMVars n).nat? with
    | some k => if t == α then return .pow (← reify α a) k else atom e
    | none => atom e
  | (``OfNat.ofNat, #[t, n, _]) =>
    match n.rawNatLit? with
    | some k => if t == α then return .num k else atom e
    | none => atom e
  | _ => atom e
where
  bin (f : Lean.Grind.CommRing.Expr → Lean.Grind.CommRing.Expr → Lean.Grind.CommRing.Expr)
      (a b : Lean.Expr) : StateT (Array Lean.Expr) MetaM Lean.Grind.CommRing.Expr := do
    return f (← reify α a) (← reify α b)
  atom (e : Lean.Expr) : StateT (Array Lean.Expr) MetaM Lean.Grind.CommRing.Expr := do
    let as ← get
    -- atoms are identified up to reducible defeq (as `ring` does), syntactic equality first
    match as.findIdx? (· == e) with
    | some i => return .var i
    | none =>
      for i in [:as.size] do
        if ← withReducible (isDefEq as[i]! e) then return .var i
      set (as.push e); return .var as.size

/-- `poly_rfl` closes a goal `lhs = rhs` in a commutative ring that is a polynomial identity
with integer coefficients in its atoms: the two sides are reified, and the normal form of
`lhs − rhs` is computed and found empty by the kernel (`decide +kernel` on `check`); soundness
is `eq_of_check`. -/
elab "poly_rfl" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← whnfR (← g.getType))
  let some (α, lhs, rhs) := t.eq? | throwError "poly_rfl: the goal is not an equality"
  let ((a, b), atoms) ← (do return (← reify α lhs, ← reify α rhs)).run #[]
  let u ← getDecLevel α
  let inst ← synthInstance (mkApp (mkConst ``CommRing [u]) α)
  let ctx ← if h : 0 < atoms.size then RArray.toExpr α id (RArray.ofArray atoms h)
    else pure (mkApp2 (mkConst ``Lean.RArray.leaf [u]) α lhs)
  let aE := Lean.Meta.Sym.Arith.ofRingExpr a
  let bE := Lean.Meta.Sym.Arith.ofRingExpr b
  let n := mkRawNatLit atoms.size
  let hty ← mkEq (mkApp3 (mkConst ``check) n aE bE) (mkConst ``Bool.true)
  let hmv ← mkFreshExprMVar hty
  g.assign (mkAppN (mkConst ``eq_of_check [u]) #[α, inst, ctx, n, aE, bE, hmv])
  replaceMainGoal [hmv.mvarId!]
  evalTactic (← `(tactic| decide +kernel))

end Tactic

end powerlib.Dynamics.PolyIdentity
