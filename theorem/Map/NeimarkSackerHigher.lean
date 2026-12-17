import theorem.Map.NeimarkSacker
import theorem.Map.DegenerateFlip
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # A pair of critical multipliers `e^{±iθ}` at every order: the first radial coefficient

`theorem/Map/NeimarkSacker.lean` decides a fixed point of a planar map with multipliers `μ, μ̄`,
`|μ| = 1`, by the first Lyapunov coefficient `ℓ₁ = Re(μ̄ c₁)` and shows that `ℓ₁ = 0` leaves it
open. This module removes that limit: at every order `N` of the expansion, under the
non-resonance `μᵐ ≠ 1` for `1 ≤ m ≤ N + 1`, the map is conjugated to its resonant normal form
and the first nonvanishing **radial coefficient** decides.

* **Polynomials in `z, z̄`** (`MvPolynomial (Fin 2) ℂ`, variable `0` for `z`, `1` for `z̄`,
  evaluated by `ev`; conjugation `cnj`, composition `comp`), their order (`OrdGE m`: every
  monomial of degree `≥ m`) and the estimates `P(φ) = O(gᵐ)`, `P(φ) − P(ψ) = O(g^{m−1} ‖φ − ψ‖)`
  (`isBigO_ev`, `isBigO_ev_sub`). A polynomial that is `O(|z|ᵉ)` agrees, as a function, with one
  of order `e` (`exists_ordGE_of_isBigO`: its homogeneous components of degree `< e` vanish by
  real scaling, `ev_homogeneousComponent_eq_zero`).
* **The normal form at every order** (`exists_normalForm`): for `Pf(z) = μ z + O(|z|²)` there are
  a near-identity polynomial change `U` and coefficients `a₀ = μ, a₁ = c₁, a₂ = c₂, …`
  (`aₖ = 0` for `2k + 1 > N`) with `U(Pf(z)) = G(U(z)) + O(|z|^{N+1})`,
  `G(w) = ∑ aₖ w^{k+1} w̄ᵏ = w ψ(|w|²)` (`nfPoly`, `ev_nfPoly`): the monomials of degree
  `d = 2, …, N` are removed one degree at a time by the homological equation
  `h(μ z) − μ h(z) = R_d(z) − (resonant part)` (`homological`, `nonres`), the change
  `U ↦ U − h ∘ U` raises the order of the remainder by one.
* **The radial coefficients** `ρₘ` of `|ψ(t)|² = ∑ ρₘ tᵐ` (`radialCoeff`, `norm_sq_nfRadial`):
  `ρ₀ = |μ|² = 1`, `ρ₁ = 2 Re(μ̄ c₁) = 2 ℓ₁`, `ρ₂ = |c₁|² + 2 Re(μ̄ c₂)` (`radialCoeff_one`,
  `radialCoeff_two`). With `V = |U(z)|²`, `V(F x) = V + ρ_M V^{M+1} + o(V^{M+1})` when
  `ρ₁ = … = ρ_{M−1} = 0` and `2M + 1 ≤ N`, so `ρ_M < 0` ⇒ locally asymptotically stable,
  `ρ_M > 0` ⇒ unstable (`neimarkSacker_of_normalForm`, `neimarkSacker_higher`; a Lyapunov
  function with decrease `c V^{M+1}`, `localAsymptoticStable_of_lyapunov_pow`);
  `neimarkSacker_higher` gives a normal form and the verdict for every normal form `(U, a, K)`
  supplied by the caller (`U ∘ Pf = nfPoly a K ∘ U + O(|z|^{N+1})`).
* **The second Lyapunov coefficient** (`neimarkSacker_second`, `N ≥ 5`): when `ℓ₁ = 0` the sign of
  `ℓ₂ = Re(μ̄ c₂) + |c₁|²/2` decides. `Re(μ̄ c₂)` alone does not: `z ↦ μ z (1 + i|z|² − |z|⁴/4)`
  has `ℓ₁ = 0`, `Re(μ̄ c₂) = −1/4 < 0` and is unstable, `ρ₂ = 1/2`
  (`ns_second_coeff_correction`).
* **A flat radial jet leaves it open** (`flat_ns_undecided`): `z ↦ μ z (1 ± e^{−1/|z|²})` have the
  jet `μ z` to every order, hence all radial coefficients `0`, and opposite verdicts.

Scope.
* Planar maps `F : ℝ² → ℝ²` in the complex coordinate `Map.cplx`, with the expansion
  `cplx (F x) = Pf(cplx x) + O(‖x‖^{N+1})` as a **hypothesis** (any polynomial `Pf` with linear
  part `μ z`); the map semantics of `theorem/Map/Defs.lean`. The normal form is constructed, and
  any normal form gives the verdict. Its first coefficient is `a₁ = Map.nsCoeff μ g` for every
  normal form, the higher ones are not unique (`theorem/Map/NeimarkSackerFirstCoeff.lean`); the
  algebraic rate at a first negative radial coefficient is `theorem/Map/NeimarkSackerRate.lean`.
  No invariant circle, no bifurcation parameter.
* The resonances `μᵐ = 1`, `m ≤ N + 1`, are excluded (they keep further monomials `z̄^{m−1}`,
  `z^{j} z̄^{k}` with `j − k − 1 = ± m`, in the normal form; the strong ones `m = 3, 4` are not
  treated here).
* The reduction of a map on `ℝⁿ` to this planar map at every order is
  `theorem/Periodic/NeimarkSackerHigherReduction.lean`.
* Generic; nothing here describes a physical system (foundation).

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §4.7 (the Neimark–Sacker
normal form) and Ch. 9 (the Chenciner bifurcation of fixed points: the normal form
`w ↦ μ w (1 + d₁ |w|² + d₂ |w|⁴) + O(|w|⁶)` and the second Lyapunov coefficient); Iooss,
*Bifurcation of Maps and Applications* (1979) (normal forms of maps at every order off the
resonances); Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*,
§23 (the homological equation); the open items of `theorem/Map/NeimarkSacker.lean`
(`Map.ns_coeff_zero_undecided`) and `theorem/Periodic/NeimarkSackerReduction.lean` (Scope:
"`Re(μ̄ c₁) = 0` is not decided"); wave-14 brief H5f, item 4 (the caller-supplied normal
form).

Results.
* Polynomials: `ev`, `cnj`, `comp`, `OrdGE`, `coeffNorm`, `coeffNorm'`, `degree_fin_two`,
  `ev_eq_sum`, `ev_add`, `ev_sub`, `ev_mul`, `ev_C`, `ev_X0`, `ev_X1`, `ev_smul`, `ev_sum`,
  `ev_monomial`, `ev_cnj`, `ev_comp`, `comp_eq_sum`; the order: `OrdGE.mono`, `ordGE_zero`,
  `ordGE_zero_poly`, `OrdGE.add`, `OrdGE.neg`, `OrdGE.sub`, `OrdGE.smul`, `OrdGE.C_mul`,
  `OrdGE.mul`, `OrdGE.pow`, `ordGE_monomial`, `ordGE_X`, `ordGE_sum`, `OrdGE.cnj`, `OrdGE.comp`.
* Estimates: `norm_ev_le`, `norm_pow_sub_pow_le`, `norm_monomial_sub_le`, `norm_ev_sub_le`,
  `isBigO_ev`, `isBigO_ev_sub`, `tendsto_ev`, `isBigO_ev_sub_pow`.
* Components: `degree_of_mem_support_homogeneousComponent`, `ordGE_homogeneousComponent`,
  `OrdGE.sub_homogeneousComponent`, `ev_homogeneousComponent_smul`,
  `ev_homogeneousComponent_eq_zero`, `exists_ordGE_of_isBigO`.
* The normal form: `resMono`, `resMono_zero`, `resMono_one`, `degree_resMono`, `nfPoly`,
  `nfRadial`, `ev_nfPoly`, `ordGE_nfPoly_sub`, `ordGE_one_nfPoly`, `nfPoly_update`, `nonres`,
  `homological`, `coeff_resMono_of_even`, **`exists_normalForm`**.
* Radial coefficients: `radPoly`, `radialCoeff`, `coeff_radPoly`, `natDegree_radPoly`,
  `eval_radPoly`, `norm_sq_nfRadial`, `radialCoeff_zero`, `radialCoeff_one`, `radialCoeff_two`,
  `isBigO_norm_sq_nfRadial`.
* Verdicts: `localAsymptoticStable_of_lyapunov_pow`, `neimarkSacker_of_normalForm`,
  **`neimarkSacker_higher`**, **`neimarkSacker_second`**.
* Examples: `twistCoeff`, `twistExample`, **`ns_second_coeff_correction`**; `flatNS`,
  `expNegInvGlue_le_pow`, `flatNS_jet`, `radialCoeff_rotation`,
  `norm_flatNS`, **`flat_ns_undecided`**.

Corrections.
The brief's "`Re(μ̄ c₂)` deciding when `Re(μ̄ c₁) = 0`" holds only for `c₁ = 0`: with
`Re(μ̄ c₁) = 0` the radial coefficient is `ρ₂ = |c₁|² + 2 Re(μ̄ c₂)`, the second Lyapunov
coefficient is `ℓ₂ = Re(μ̄ c₂) + |c₁|²/2`, and `ns_second_coeff_correction` is unstable with
`Re(μ̄ c₂) < 0`.

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

open Filter Topology Asymptotics ComplexConjugate MvPolynomial

namespace powerlib.Map.NeimarkSackerHigher

/-! ## Polynomials in `z` and `z̄` -/

section Poly

/-- A polynomial `P(z, z̄)` (the variable `0` is `z`, the variable `1` is `z̄`) evaluated at `z`. -/
def ev (P : MvPolynomial (Fin 2) ℂ) (z : ℂ) : ℂ := eval ![z, conj z] P

/-- All monomials `zʲ z̄ᵏ` of `P` have degree `j + k ≥ m`. -/
def OrdGE (m : ℕ) (P : MvPolynomial (Fin 2) ℂ) : Prop := ∀ s ∈ P.support, m ≤ s.degree

@[tmio T, powerlib_foundation] theorem degree_fin_two (s : Fin 2 →₀ ℕ) :
    s.degree = s 0 + s 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

@[tmio T, powerlib_foundation] theorem ev_eq_sum (P : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    ev P z = ∑ s ∈ P.support, P.coeff s * (z ^ s 0 * conj z ^ s 1) := by
  rw [ev, eval_eq']
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fin.prod_univ_two]
  rfl

@[simp, tmio T, powerlib_foundation] theorem ev_add (P Q : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    ev (P + Q) z = ev P z + ev Q z := map_add _ _ _

@[simp, tmio T, powerlib_foundation] theorem ev_sub (P Q : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    ev (P - Q) z = ev P z - ev Q z := map_sub _ _ _

@[simp, tmio T, powerlib_foundation] theorem ev_mul (P Q : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    ev (P * Q) z = ev P z * ev Q z := map_mul _ _ _

@[simp, tmio T, powerlib_foundation] theorem ev_C (a : ℂ) (z : ℂ) : ev (C a) z = a := eval_C _

@[simp, tmio T, powerlib_foundation] theorem ev_X0 (z : ℂ) : ev (X 0) z = z := eval_X _

@[simp, tmio T, powerlib_foundation] theorem ev_X1 (z : ℂ) : ev (X 1) z = conj z := eval_X _

@[simp, tmio T, powerlib_foundation] theorem ev_smul (a : ℂ) (P : MvPolynomial (Fin 2) ℂ)
    (z : ℂ) : ev (a • P) z = a * ev P z := by
  rw [smul_eq_C_mul, ev_mul, ev_C]

@[tmio T, powerlib_foundation] theorem ev_sum {ι : Type*} (S : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℂ) (z : ℂ) : ev (∑ i ∈ S, f i) z = ∑ i ∈ S, ev (f i) z :=
  map_sum _ _ _

@[tmio T, powerlib_foundation] theorem ev_monomial (s : Fin 2 →₀ ℕ) (a z : ℂ) :
    ev (monomial s a) z = a * (z ^ s 0 * conj z ^ s 1) := by
  rw [ev, eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  rfl

/-- The conjugate polynomial: `P̄(z, z̄) = conj (P(z, z̄))`. -/
def cnj (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  rename (Equiv.swap (0 : Fin 2) 1) (map (starRingEnd ℂ) P)

@[tmio T, powerlib_foundation] theorem ev_cnj (P : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    ev (cnj P) z = conj (ev P z) := by
  have hx : ![z, conj z] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = (starRingEnd ℂ) ∘ ![z, conj z] := by
    funext i; fin_cases i <;> simp
  rw [ev, cnj, eval_rename, eval_map, hx, ev, eval, coe_eval₂Hom, eval₂_comp_left,
    RingHom.comp_id]

/-- The composition `P(Q(z, z̄), Q̄(z, z̄))`. -/
def comp (P Q : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ := bind₁ ![Q, cnj Q] P

@[tmio T, powerlib_foundation] theorem ev_comp (P Q : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    ev (comp P Q) z = ev P (ev Q z) := by
  have h := aeval_bind₁ (R := ℂ) (S := ℂ) ![z, conj z] ![Q, cnj Q] P
  simp only [aeval_eq_eval] at h
  have hf : (fun i => eval ![z, conj z] (![Q, cnj Q] i)) = ![ev Q z, conj (ev Q z)] := by
    funext i
    fin_cases i
    · rfl
    · exact ev_cnj Q z
  rw [ev, comp, h, hf]; rfl

/-! ### The order of a polynomial -/

variable {m m' : ℕ} {P Q : MvPolynomial (Fin 2) ℂ}

@[tmio T, powerlib_foundation] theorem OrdGE.mono (h : OrdGE m P) (hm : m' ≤ m) : OrdGE m' P :=
  fun s hs => hm.trans (h s hs)

@[tmio T, powerlib_foundation] theorem ordGE_zero (P : MvPolynomial (Fin 2) ℂ) : OrdGE 0 P :=
  fun _ _ => Nat.zero_le _

@[tmio T, powerlib_foundation] theorem ordGE_zero_poly (m : ℕ) :
    OrdGE m (0 : MvPolynomial (Fin 2) ℂ) := fun s hs => by simp at hs

@[tmio T, powerlib_foundation] theorem OrdGE.add (hP : OrdGE m P) (hQ : OrdGE m Q) :
    OrdGE m (P + Q) := by
  classical
  intro s hs
  rcases Finset.mem_union.mp (support_add hs) with h | h
  exacts [hP s h, hQ s h]

@[tmio T, powerlib_foundation] theorem OrdGE.neg (hP : OrdGE m P) : OrdGE m (-P) :=
  fun s hs => hP s (by rwa [support_neg] at hs)

@[tmio T, powerlib_foundation] theorem OrdGE.sub (hP : OrdGE m P) (hQ : OrdGE m Q) :
    OrdGE m (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

@[tmio T, powerlib_foundation] theorem OrdGE.smul (a : ℂ) (hP : OrdGE m P) : OrdGE m (a • P) :=
  fun s hs => hP s (support_smul hs)

@[tmio T, powerlib_foundation] theorem OrdGE.C_mul (a : ℂ) (hP : OrdGE m P) :
    OrdGE m (C a * P) := by
  rw [← smul_eq_C_mul]; exact hP.smul a

@[tmio T, powerlib_foundation] theorem OrdGE.mul {a b : ℕ} (hP : OrdGE a P) (hQ : OrdGE b Q) :
    OrdGE (a + b) (P * Q) := by
  classical
  intro s hs
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul P Q hs)
  rw [map_add]
  exact Nat.add_le_add (hP u hu) (hQ v hv)

@[tmio T, powerlib_foundation] theorem OrdGE.pow {a : ℕ} (hP : OrdGE a P) (k : ℕ) :
    OrdGE (a * k) (P ^ k) := by
  induction k with
  | zero => exact ordGE_zero _
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hP

@[tmio T, powerlib_foundation] theorem ordGE_monomial {s : Fin 2 →₀ ℕ} (c : ℂ)
    (h : m ≤ s.degree) : OrdGE m (monomial s c) := by
  classical
  intro t ht
  rw [Finset.mem_singleton.mp (support_monomial_subset ht)]
  exact h

@[tmio T, powerlib_foundation] theorem ordGE_X (i : Fin 2) :
    OrdGE 1 (X i : MvPolynomial (Fin 2) ℂ) := by
  intro s hs
  rw [support_X, Finset.mem_singleton] at hs
  rw [hs, Finsupp.degree_single]

@[tmio T, powerlib_foundation] theorem ordGE_sum {ι : Type*} (S : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℂ) (h : ∀ i ∈ S, OrdGE m (f i)) : OrdGE m (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ordGE_zero_poly m
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

@[tmio T, powerlib_foundation] theorem OrdGE.cnj (hP : OrdGE m P) : OrdGE m (cnj P) := by
  classical
  intro s hs
  rw [NeimarkSackerHigher.cnj, support_rename_of_injective (Equiv.swap (0 : Fin 2) 1).injective]
    at hs
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  have h := hP t (support_map_subset _ _ ht)
  have h0 : (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) t) 0 = t 1 := by
    have := Finsupp.mapDomain_apply_of_injective (Equiv.swap (0 : Fin 2) 1).injective t 1
    rwa [Equiv.swap_apply_right] at this
  have h1 : (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) t) 1 = t 0 := by
    have := Finsupp.mapDomain_apply_of_injective (Equiv.swap (0 : Fin 2) 1).injective t 0
    rwa [Equiv.swap_apply_left] at this
  rw [degree_fin_two] at h ⊢
  rw [h0, h1]
  omega

/-- The composition as a sum: `P(Q, Q̄) = ∑ₛ cₛ Q^{s₀} Q̄^{s₁}`. -/
@[tmio T, powerlib_foundation] theorem comp_eq_sum (P Q : MvPolynomial (Fin 2) ℂ) :
    comp P Q = ∑ s ∈ P.support, C (P.coeff s) * (Q ^ s 0 * cnj Q ^ s 1) := by
  show aeval ![Q, cnj Q] P = _
  rw [aeval_def, eval₂_eq', algebraMap_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fin.prod_univ_two]
  rfl

@[tmio T, powerlib_foundation] theorem OrdGE.comp {d : ℕ} (hP : OrdGE d P) (hQ : OrdGE 1 Q) :
    OrdGE d (comp P Q) := by
  rw [comp_eq_sum]
  refine ordGE_sum _ _ fun s hs => OrdGE.C_mul _ ?_
  have h := (hQ.pow (s 0)).mul (hQ.cnj.pow (s 1))
  rw [one_mul, one_mul, ← degree_fin_two] at h
  exact h.mono (hP s hs)

/-! ### Estimates -/

/-- The sum of the moduli of the coefficients. -/
def coeffNorm (P : MvPolynomial (Fin 2) ℂ) : ℝ := ∑ s ∈ P.support, ‖P.coeff s‖

/-- The sum of the moduli of the coefficients weighted by the degrees. -/
def coeffNorm' (P : MvPolynomial (Fin 2) ℂ) : ℝ := ∑ s ∈ P.support, ‖P.coeff s‖ * s.degree

@[tmio T, powerlib_foundation] theorem norm_ev_le (hP : OrdGE m P) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖ev P z‖ ≤ coeffNorm P * ‖z‖ ^ m := by
  rw [ev_eq_sum, coeffNorm, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add, ← degree_fin_two]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hz (hP s hs))
    (norm_nonneg _)

/-- `‖xʲ − yʲ‖ ≤ j Mʲ⁻¹ ‖x − y‖` for `‖x‖, ‖y‖ ≤ M`. -/
@[tmio T, powerlib_foundation] theorem norm_pow_sub_pow_le {x y : ℂ} {M : ℝ} (hx : ‖x‖ ≤ M)
    (hy : ‖y‖ ≤ M) (j : ℕ) : ‖x ^ j - y ^ j‖ ≤ j * M ^ (j - 1) * ‖x - y‖ := by
  have hM : 0 ≤ M := (norm_nonneg x).trans hx
  induction j with
  | zero => simp
  | succ j ih =>
    have e : x ^ (j + 1) - y ^ (j + 1) = x * (x ^ j - y ^ j) + (x - y) * y ^ j := by ring
    rw [e]
    calc ‖x * (x ^ j - y ^ j) + (x - y) * y ^ j‖
        ≤ ‖x‖ * ‖x ^ j - y ^ j‖ + ‖x - y‖ * ‖y‖ ^ j := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ M * (j * M ^ (j - 1) * ‖x - y‖) + ‖x - y‖ * M ^ j := by
          gcongr
      _ = (j + 1 : ℕ) * M ^ (j + 1 - 1) * ‖x - y‖ := by
          rcases j with _ | j
          · simp
          · rw [show j + 1 + 1 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega]
            push_cast
            ring

/-- `‖aʲ āᵏ − bʲ b̄ᵏ‖ ≤ (j + k) M^{j+k−1} ‖a − b‖` for `‖a‖, ‖b‖ ≤ M`. -/
@[tmio T, powerlib_foundation] theorem norm_monomial_sub_le {a b : ℂ} {M : ℝ} (ha : ‖a‖ ≤ M)
    (hb : ‖b‖ ≤ M) (j k : ℕ) :
    ‖a ^ j * conj a ^ k - b ^ j * conj b ^ k‖ ≤ (j + k : ℕ) * M ^ (j + k - 1) * ‖a - b‖ := by
  have hM : 0 ≤ M := (norm_nonneg a).trans ha
  have ha' : ‖conj a‖ ≤ M := by rwa [Complex.norm_conj]
  have hb' : ‖conj b‖ ≤ M := by rwa [Complex.norm_conj]
  have e : a ^ j * conj a ^ k - b ^ j * conj b ^ k =
      (a ^ j - b ^ j) * conj a ^ k + b ^ j * (conj a ^ k - conj b ^ k) := by ring
  have h1 := norm_pow_sub_pow_le ha hb j
  have h2 := norm_pow_sub_pow_le ha' hb' k
  rw [← map_sub, Complex.norm_conj] at h2
  rw [e]
  calc ‖(a ^ j - b ^ j) * conj a ^ k + b ^ j * (conj a ^ k - conj b ^ k)‖
      ≤ ‖a ^ j - b ^ j‖ * M ^ k + M ^ j * ‖conj a ^ k - conj b ^ k‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_pow, norm_pow]
        gcongr
    _ ≤ j * M ^ (j - 1) * ‖a - b‖ * M ^ k + M ^ j * (k * M ^ (k - 1) * ‖a - b‖) := by gcongr
    _ = (j + k : ℕ) * M ^ (j + k - 1) * ‖a - b‖ := by
        rcases j with _ | j <;> rcases k with _ | k
        · simp
        · simp
        · simp
        · rw [show j + 1 + (k + 1) - 1 = j + 1 + k by omega, show j + 1 - 1 = j by omega,
            show k + 1 - 1 = k by omega]
          push_cast
          ring

@[tmio T, powerlib_foundation] theorem norm_ev_sub_le (hP : OrdGE m P) (hm : 1 ≤ m)
    {a b : ℂ} {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hM : M ≤ 1) :
    ‖ev P a - ev P b‖ ≤ coeffNorm' P * M ^ (m - 1) * ‖a - b‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg a).trans ha
  rw [ev_eq_sum, ev_eq_sum, ← Finset.sum_sub_distrib, coeffNorm', Finset.sum_mul,
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [← mul_sub, norm_mul]
  have h := norm_monomial_sub_le ha hb (s 0) (s 1)
  rw [← degree_fin_two] at h
  have hdeg := hP s hs
  calc ‖P.coeff s‖ * ‖a ^ s 0 * conj a ^ s 1 - b ^ s 0 * conj b ^ s 1‖
      ≤ ‖P.coeff s‖ * (s.degree * M ^ (s.degree - 1) * ‖a - b‖) := by gcongr
    _ ≤ ‖P.coeff s‖ * (s.degree * M ^ (m - 1) * ‖a - b‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hM0 hM (by omega)) (Nat.cast_nonneg _)) (norm_nonneg _))
          (norm_nonneg _)
    _ = ‖P.coeff s‖ * s.degree * M ^ (m - 1) * ‖a - b‖ := by ring

/-- A polynomial of order `m` of a small function `φ = O(g)` is `O(gᵐ)`. -/
@[tmio T, powerlib_foundation] theorem isBigO_ev {Z : Type*} {l : Filter Z} (hP : OrdGE m P)
    {φ : Z → ℂ} {g : Z → ℝ} (hφ : φ =O[l] g) (hφ0 : Tendsto φ l (𝓝 0)) :
    (fun t => ev P (φ t)) =O[l] fun t => g t ^ m := by
  have h1 : (fun t => ev P (φ t)) =O[l] fun t => ‖φ t‖ ^ m := by
    refine IsBigO.of_bound (coeffNorm P) ?_
    filter_upwards [hφ0.norm (by simpa using Iic_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht
    rw [norm_pow, norm_norm]
    exact norm_ev_le hP (by simpa using ht)
  exact h1.trans (hφ.norm_left.pow m)

/-- The difference of a polynomial of order `m ≥ 1` at two small functions `φ, ψ = O(g)` is
`O(g^{m−1} ‖φ − ψ‖)`. -/
@[tmio T, powerlib_foundation] theorem isBigO_ev_sub {Z : Type*} {l : Filter Z} (hP : OrdGE m P)
    (hm : 1 ≤ m) {φ ψ : Z → ℂ} {g : Z → ℝ} (hφ : φ =O[l] g) (hψ : ψ =O[l] g)
    (hφ0 : Tendsto φ l (𝓝 0)) (hψ0 : Tendsto ψ l (𝓝 0)) :
    (fun t => ev P (φ t) - ev P (ψ t)) =O[l] fun t => g t ^ (m - 1) * ‖φ t - ψ t‖ := by
  have hsum : (fun t => ‖φ t‖ + ‖ψ t‖) =O[l] g := hφ.norm_left.add hψ.norm_left
  have h1 : (fun t => ev P (φ t) - ev P (ψ t)) =O[l]
      fun t => (‖φ t‖ + ‖ψ t‖) ^ (m - 1) * ‖φ t - ψ t‖ := by
    refine IsBigO.of_bound (coeffNorm' P) ?_
    have hs : Tendsto (fun t => ‖φ t‖ + ‖ψ t‖) l (𝓝 0) := by
      simpa using hφ0.norm.add hψ0.norm
    filter_upwards [hs (Iic_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht
    have ht' : ‖φ t‖ + ‖ψ t‖ ≤ 1 := ht
    rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
    exact norm_ev_sub_le hP hm (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _)) ht'
  exact h1.trans ((hsum.pow (m - 1)).mul (isBigO_refl _ _))

/-! ### Homogeneous components and the scaling argument -/

@[tmio T, powerlib_foundation] theorem degree_of_mem_support_homogeneousComponent {k : ℕ}
    {s : Fin 2 →₀ ℕ} (hs : s ∈ (homogeneousComponent k P).support) : s.degree = k := by
  have h := homogeneousComponent_isHomogeneous k P (mem_support_iff.mp hs)
  rw [Finsupp.degree_eq_weight_one]
  exact h

@[tmio T, powerlib_foundation] theorem ordGE_homogeneousComponent (k : ℕ)
    (P : MvPolynomial (Fin 2) ℂ) : OrdGE k (homogeneousComponent k P) :=
  fun _ hs => (degree_of_mem_support_homogeneousComponent hs).ge

/-- Removing the component of the lowest degree `k` raises the order. -/
@[tmio T, powerlib_foundation] theorem OrdGE.sub_homogeneousComponent {k : ℕ}
    (hP : OrdGE k P) : OrdGE (k + 1) (P - homogeneousComponent k P) := by
  intro s hs
  rw [mem_support_iff, coeff_sub, coeff_homogeneousComponent] at hs
  split_ifs at hs with h
  · simp at hs
  · have hs' : s ∈ P.support := mem_support_iff.mpr (by simpa using hs)
    exact lt_of_le_of_ne (hP s hs') (Ne.symm h)

/-- A homogeneous component is homogeneous under real scaling: `P_k(t z) = tᵏ P_k(z)`. -/
@[tmio T, powerlib_foundation] theorem ev_homogeneousComponent_smul (k : ℕ)
    (P : MvPolynomial (Fin 2) ℂ) (t : ℝ) (z : ℂ) :
    ev (homogeneousComponent k P) ((t : ℂ) * z) =
      (t : ℂ) ^ k * ev (homogeneousComponent k P) z := by
  rw [ev_eq_sum, ev_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd := degree_of_mem_support_homogeneousComponent hs
  rw [degree_fin_two] at hd
  rw [map_mul, Complex.conj_ofReal, mul_pow, mul_pow, ← hd, pow_add]
  ring

/-- **A polynomial of order `k` that is `O(|z|^{k+1})` has a vanishing component of degree `k`**
(as a function): `P(t z) = tᵏ P_k(z) + O(t^{k+1})` for real `t → 0⁺`. -/
@[tmio T, powerlib_foundation] theorem ev_homogeneousComponent_eq_zero {k : ℕ} (hP : OrdGE k P)
    (hO : (fun z => ev P z) =O[𝓝 0] fun z => ‖z‖ ^ (k + 1)) (z : ℂ) :
    ev (homogeneousComponent k P) z = 0 := by
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hC
  set A := ev (homogeneousComponent k P) z with hA
  set R := P - homogeneousComponent k P with hR
  have hRo : OrdGE (k + 1) R := hP.sub_homogeneousComponent
  set K := (|C| + coeffNorm R) * ‖z‖ ^ (k + 1) with hK
  have hε : 0 < min r 1 / (‖z‖ + 1) := by positivity
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖A‖ ≤ t * K := by
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    have htz : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have hsmall : t * ‖z‖ < min r 1 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < ‖z‖ + 1)).mp ht1
      nlinarith [norm_nonneg z]
    have hsplit : ev P ((t : ℂ) * z) = (t : ℂ) ^ k * A + ev R ((t : ℂ) * z) := by
      rw [hA, ← ev_homogeneousComponent_smul, hR, ev_sub]; ring
    have h1 : ‖ev P ((t : ℂ) * z)‖ ≤ |C| * (t * ‖z‖) ^ (k + 1) := by
      have := hball (show dist ((t : ℂ) * z) 0 < r by
        rw [dist_zero_right, htz]; exact hsmall.trans_le (min_le_left _ _))
      rw [norm_pow, norm_norm, htz] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    have h2 : ‖ev R ((t : ℂ) * z)‖ ≤ coeffNorm R * (t * ‖z‖) ^ (k + 1) := by
      rw [← htz]; exact norm_ev_le hRo (by rw [htz]; exact hsmall.le.trans (min_le_right _ _))
    have h3 : t ^ k * ‖A‖ ≤ t ^ k * (t * K) := by
      have e : (t : ℂ) ^ k * A = ev P ((t : ℂ) * z) - ev R ((t : ℂ) * z) := by
        rw [hsplit]; ring
      have := congrArg norm e
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le] at this
      rw [this]
      calc ‖ev P ((t : ℂ) * z) - ev R ((t : ℂ) * z)‖
          ≤ ‖ev P ((t : ℂ) * z)‖ + ‖ev R ((t : ℂ) * z)‖ := norm_sub_le _ _
        _ ≤ |C| * (t * ‖z‖) ^ (k + 1) + coeffNorm R * (t * ‖z‖) ^ (k + 1) := add_le_add h1 h2
        _ = t ^ k * (t * K) := by rw [hK]; ring
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hlim : Tendsto (fun t : ℝ => t * K) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t * K) (𝓝 0) (𝓝 (0 * K)) := tendsto_id.mul_const K
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact norm_le_zero_iff.mp (ge_of_tendsto hlim hev)

/-- **A polynomial that is `O(|z|^e)` agrees, as a function, with a polynomial of order `e`.** -/
@[tmio T, powerlib_foundation] theorem exists_ordGE_of_isBigO {e : ℕ}
    (hO : (fun z => ev P z) =O[𝓝 0] fun z => ‖z‖ ^ e) :
    ∃ P' : MvPolynomial (Fin 2) ℂ, OrdGE e P' ∧ ∀ z, ev P' z = ev P z := by
  induction e with
  | zero => exact ⟨P, ordGE_zero P, fun _ => rfl⟩
  | succ e ih =>
    have hO' : (fun z => ev P z) =O[𝓝 0] fun z => ‖z‖ ^ e :=
      hO.trans (Dynamics.isBigO_pow_of_tendsto tendsto_norm_zero (Nat.le_succ e))
    obtain ⟨P', hP', hev⟩ := ih hO'
    have hO'' : (fun z => ev P' z) =O[𝓝 0] fun z => ‖z‖ ^ (e + 1) := by
      simp_rw [hev]; exact hO
    refine ⟨P' - homogeneousComponent e P', hP'.sub_homogeneousComponent, fun z => ?_⟩
    rw [ev_sub, ev_homogeneousComponent_eq_zero hP' hO'' z, sub_zero, hev]

end Poly

/-! ## The resonant normal form at every order -/

section NormalForm

/-- The resonant monomial `z^{k+1} z̄ᵏ`. -/
def resMono (k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (k + 1) + Finsupp.single 1 k

@[tmio T, powerlib_foundation] theorem resMono_zero (k : ℕ) : resMono k 0 = k + 1 := by
  simp [resMono]

@[tmio T, powerlib_foundation] theorem resMono_one (k : ℕ) : resMono k 1 = k := by
  simp [resMono]

@[tmio T, powerlib_foundation] theorem degree_resMono (k : ℕ) :
    (resMono k).degree = 2 * k + 1 := by
  rw [degree_fin_two, resMono_zero, resMono_one]; ring

/-- **The resonant normal form** `G(w) = ∑_{k ≤ K} aₖ w^{k+1} w̄ᵏ = w ψ(|w|²)`,
`ψ(t) = ∑_{k ≤ K} aₖ tᵏ` (`a₀ = μ`, `aₖ = cₖ` the normal-form coefficients). -/
def nfPoly (a : ℕ → ℂ) (K : ℕ) : MvPolynomial (Fin 2) ℂ :=
  ∑ k ∈ Finset.range (K + 1), monomial (resMono k) (a k)

/-- The radial factor `ψ(t) = ∑_{k ≤ K} aₖ tᵏ` of the normal form. -/
def nfRadial (a : ℕ → ℂ) (K : ℕ) (t : ℝ) : ℂ := ∑ k ∈ Finset.range (K + 1), a k * (t : ℂ) ^ k

@[tmio T, powerlib_foundation] theorem ev_nfPoly (a : ℕ → ℂ) (K : ℕ) (w : ℂ) :
    ev (nfPoly a K) w = w * nfRadial a K (‖w‖ ^ 2) := by
  have hw : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [nfPoly, nfRadial, ev_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ev_monomial, resMono_zero, resMono_one, ← hw, pow_succ]
  ring

/-- The normal form minus its linear part has order two (in fact three). -/
@[tmio T, powerlib_foundation] theorem ordGE_nfPoly_sub (a : ℕ → ℂ) (K : ℕ) :
    OrdGE 2 (nfPoly a K - C (a 0) * X 0) := by
  have e : nfPoly a K - C (a 0) * X 0 =
      ∑ k ∈ Finset.range K, monomial (resMono (k + 1)) (a (k + 1)) := by
    rw [nfPoly, Finset.sum_range_succ', C_mul_X_eq_monomial]
    have : resMono 0 = Finsupp.single 0 1 := by simp [resMono]
    rw [this]; abel
  rw [e]
  refine ordGE_sum _ _ fun k _ => ordGE_monomial _ ?_
  rw [degree_resMono]; omega

@[tmio T, powerlib_foundation] theorem ordGE_one_nfPoly (a : ℕ → ℂ) (K : ℕ) :
    OrdGE 1 (nfPoly a K) :=
  ordGE_sum _ _ fun k _ => ordGE_monomial _ (by rw [degree_resMono]; omega)

/-- Changing one coefficient of the normal form adds one resonant monomial. -/
@[tmio T, powerlib_foundation] theorem nfPoly_update (a : ℕ → ℂ) {K k : ℕ} (hk : k ≤ K)
    (c : ℂ) : nfPoly (Function.update a k c) K = nfPoly a K + monomial (resMono k) (c - a k) := by
  rw [nfPoly, nfPoly, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)),
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)),
    Function.update_self]
  have : ∑ x ∈ (Finset.range (K + 1)).erase k, monomial (resMono x) (Function.update a k c x) =
      ∑ x ∈ (Finset.range (K + 1)).erase k, monomial (resMono x) (a x) :=
    Finset.sum_congr rfl fun x hx => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, map_sub]
  abel

/-- **Non-resonance of a monomial.** For `|μ| = 1`, `μᵐ ≠ 1` (`1 ≤ m ≤ d + 1`) and a monomial
`zʲ z̄ᵏ` of degree `j + k = d` other than the resonant `z^{k+1} z̄ᵏ`: `μʲ μ̄ᵏ ≠ μ`. -/
@[tmio T, powerlib_foundation] theorem nonres {μ : ℂ} (hμ : ‖μ‖ = 1) {d : ℕ}
    (hres : ∀ m : ℕ, 1 ≤ m → m ≤ d + 1 → μ ^ m ≠ 1) {s : Fin 2 →₀ ℕ} (hs : s.degree = d)
    (hne : s ≠ resMono (d / 2)) : μ ^ s 0 * conj μ ^ s 1 - μ ≠ 0 := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  rw [degree_fin_two] at hs
  have hs01 : s 0 ≠ s 1 + 1 := by
    intro h
    apply hne
    ext i
    fin_cases i
    · show s 0 = resMono (d / 2) 0
      rw [resMono_zero]; omega
    · show s 1 = resMono (d / 2) 1
      rw [resMono_one]; omega
  intro h
  have h' : μ ^ s 0 = μ ^ (s 1 + 1) := by
    have e : μ ^ s 0 * conj μ ^ s 1 * μ ^ s 1 = μ ^ s 0 := by
      rw [mul_assoc, ← mul_pow, mul_comm (conj μ), hμc, one_pow, mul_one]
    rw [← e, sub_eq_zero.mp h, pow_succ]; ring
  rcases Nat.lt_or_gt_of_ne hs01 with hlt | hgt
  · apply hres (s 1 + 1 - s 0) (by omega) (by omega)
    have e : μ ^ (s 1 + 1 - s 0) * μ ^ s 0 = μ ^ (s 1 + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le]
    rw [← h'] at e
    exact (mul_eq_right₀ (pow_ne_zero _ hμ0)).mp e
  · apply hres (s 0 - (s 1 + 1)) (by omega) (by omega)
    have e : μ ^ (s 0 - (s 1 + 1)) * μ ^ (s 1 + 1) = μ ^ s 0 := by
      rw [← pow_add, Nat.sub_add_cancel hgt.le]
    rw [h'] at e
    exact (mul_eq_right₀ (pow_ne_zero _ hμ0)).mp e

/-- **The homological equation at degree `d`.** Every polynomial `R_d` homogeneous of degree `d`
splits as `R_d(z) = h(μ z) − μ h(z) + c z^{k+1} z̄ᵏ` (`k = d/2`, `c` the coefficient of the
resonant monomial, `0` for even `d`), `h` homogeneous of degree `d`, off the strong resonances. -/
@[tmio T, powerlib_foundation] theorem homological {μ : ℂ} (hμ : ‖μ‖ = 1) {d : ℕ}
    (hres : ∀ m : ℕ, 1 ≤ m → m ≤ d + 1 → μ ^ m ≠ 1) (R : MvPolynomial (Fin 2) ℂ) :
    ∃ h : MvPolynomial (Fin 2) ℂ, OrdGE d h ∧ ∀ z, ev (homogeneousComponent d R) z =
      ev h (μ * z) - μ * ev h z +
        ev (monomial (resMono (d / 2)) ((homogeneousComponent d R).coeff (resMono (d / 2)))) z := by
  classical
  set Rd := homogeneousComponent d R with hRd
  set h : MvPolynomial (Fin 2) ℂ := ∑ s ∈ Rd.support, monomial s
    (if s = resMono (d / 2) then 0 else Rd.coeff s / (μ ^ s 0 * conj μ ^ s 1 - μ)) with hh
  refine ⟨h, ordGE_sum _ _ fun s hs => ordGE_monomial _
    (degree_of_mem_support_homogeneousComponent hs).ge, fun z => ?_⟩
  have hsplit : ∀ s ∈ Rd.support, Rd.coeff s * (z ^ s 0 * conj z ^ s 1) =
      ((if s = resMono (d / 2) then 0 else Rd.coeff s / (μ ^ s 0 * conj μ ^ s 1 - μ)) *
        ((μ * z) ^ s 0 * conj (μ * z) ^ s 1) -
      μ * ((if s = resMono (d / 2) then 0 else Rd.coeff s / (μ ^ s 0 * conj μ ^ s 1 - μ)) *
        (z ^ s 0 * conj z ^ s 1))) +
      (if s = resMono (d / 2) then Rd.coeff s * (z ^ s 0 * conj z ^ s 1) else 0) := by
    intro s hs
    split_ifs with he
    · ring
    · have hn := nonres hμ hres (degree_of_mem_support_homogeneousComponent hs) he
      rw [map_mul, mul_pow, mul_pow]
      field_simp
      ring
  rw [ev_eq_sum, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', hh, ev_sum, ev_sum, Finset.mul_sum]
  simp only [ev_monomial]
  congr 1
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm, zero_mul]

/-- An even degree has no resonant monomial. -/
@[tmio T, powerlib_foundation] theorem coeff_resMono_of_even (R : MvPolynomial (Fin 2) ℂ) {d : ℕ}
    (hd : Even d) : (homogeneousComponent d R).coeff (resMono (d / 2)) = 0 := by
  rw [coeff_homogeneousComponent, degree_resMono]
  obtain ⟨j, rfl⟩ := hd
  simp only [ite_eq_right_iff]
  omega

@[tmio T, powerlib_foundation] theorem tendsto_ev {Z : Type*} {l : Filter Z}
    {P : MvPolynomial (Fin 2) ℂ} (hP : OrdGE 1 P) {φ : Z → ℂ} (hφ : Tendsto φ l (𝓝 0)) :
    Tendsto (fun t => ev P (φ t)) l (𝓝 0) := by
  have h := isBigO_ev hP (isBigO_refl φ l).norm_right hφ
  refine h.trans_tendsto ?_
  simpa using hφ.norm

/-- The difference estimate at `𝓝 0` with the size of the difference given:
`P(φ) − P(ψ) = O(|z|^{m − 1 + e})` when `φ, ψ = O(|z|)` and `φ − ψ = O(|z|^e)`. -/
@[tmio T, powerlib_foundation] theorem isBigO_ev_sub_pow {E : Type*} [NormedAddCommGroup E]
    {m e : ℕ} {P : MvPolynomial (Fin 2) ℂ}
    (hP : OrdGE m P) (hm : 1 ≤ m) {φ ψ : E → ℂ} (hφ : φ =O[𝓝 0] fun z => ‖z‖)
    (hψ : ψ =O[𝓝 0] fun z => ‖z‖) (hφ0 : Tendsto φ (𝓝 0) (𝓝 0))
    (hψ0 : Tendsto ψ (𝓝 0) (𝓝 0)) (hd : (fun z => φ z - ψ z) =O[𝓝 0] fun z => ‖z‖ ^ e) :
    (fun z => ev P (φ z) - ev P (ψ z)) =O[𝓝 0] fun z => ‖z‖ ^ (m - 1 + e) := by
  refine (isBigO_ev_sub hP hm hφ hψ hφ0 hψ0).trans ?_
  refine ((isBigO_refl (fun z : E => ‖z‖ ^ (m - 1)) _).mul hd.norm_left).congr_right ?_
  intro z
  rw [pow_add]

/-- **Existence of the resonant normal form at every order.** Let `|μ| = 1`, `μᵐ ≠ 1` for
`1 ≤ m ≤ N + 1`, and let `Pf` be a polynomial in `z, z̄` with linear part `μ z`
(`Pf − μ z` of order two). There are a near-identity polynomial change `U` (`U − z` of order two)
and coefficients `a₀ = μ, a₁, …` (`aₖ = 0` for `2k + 1 > N`) with
`U(Pf(z)) − G(U(z)) = O(|z|^{N+1})`, `G = nfPoly a N`: the monomials `zʲ z̄ᵏ` of degree
`2 ≤ j + k ≤ N` are removed one degree at a time (`homological`), except the resonant
`z^{k+1} z̄ᵏ`. The remainder is a polynomial of order `N + 1`. -/
@[tmio T, powerlib_foundation] theorem exists_normalForm {μ : ℂ} (hμ : ‖μ‖ = 1) {N : ℕ}
    (hN : 1 ≤ N) (hres : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → μ ^ m ≠ 1) {Pf : MvPolynomial (Fin 2) ℂ}
    (hPf : OrdGE 2 (Pf - C μ * X 0)) :
    ∃ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ), OrdGE 2 (U - X 0) ∧ a 0 = μ ∧
      (∀ k, N ≤ 2 * k → a k = 0) ∧ ∃ R : MvPolynomial (Fin 2) ℂ, OrdGE (N + 1) R ∧
        ∀ z, ev U (ev Pf z) - ev (nfPoly a N) (ev U z) = ev R z := by
  have hz : (fun z : ℂ => z) =O[𝓝 0] fun z => ‖z‖ := (isBigO_refl _ _).norm_right
  have hz0 : Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0) := tendsto_id
  have hPf1 : OrdGE 1 Pf := by
    have := ((ordGE_X 0).C_mul μ).add (hPf.mono one_le_two)
    rwa [add_sub_cancel] at this
  have hpfO : (fun z => ev Pf z) =O[𝓝 0] fun z => ‖z‖ :=
    (isBigO_ev hPf1 hz hz0).congr_right fun z => pow_one _
  have hpf0 : Tendsto (fun z => ev Pf z) (𝓝 0) (𝓝 0) := tendsto_ev hPf1 hz0
  have hpf2 : (fun z => ev Pf z - μ * z) =O[𝓝 0] fun z => ‖z‖ ^ 2 :=
    (isBigO_ev hPf hz hz0).congr_left fun z => by simp
  suffices H : ∀ d, 2 ≤ d → d ≤ N + 1 → ∃ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ),
      OrdGE 2 (U - X 0) ∧ a 0 = μ ∧ (∀ k, d ≤ 2 * k + 1 → a k = 0) ∧
        ∃ R : MvPolynomial (Fin 2) ℂ, OrdGE d R ∧
          ∀ z, ev U (ev Pf z) - ev (nfPoly a N) (ev U z) = ev R z by
    obtain ⟨U, a, hU, ha0, haz, R, hR, hid⟩ := H (N + 1) (by omega) le_rfl
    refine ⟨U, a, hU, ha0, ?_, R, hR, hid⟩
    intro k hk
    exact haz k (by omega)
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    intro _
    refine ⟨X 0, fun k => if k = 0 then μ else 0, by simpa using ordGE_zero_poly 2, by simp,
      fun k hk => by simp only [ite_eq_right_iff]; omega, Pf - C μ * X 0, hPf, fun z => ?_⟩
    rw [ev_nfPoly, nfRadial, Finset.sum_eq_single 0
      (fun k _ hk => by simp only [hk, ite_false, zero_mul])
      (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h)]
    simp only [ite_true, pow_zero, mul_one, ev_X0, ev_sub, ev_mul, ev_C]
    ring
  | succ d hd ih =>
    intro hdN
    obtain ⟨U, a, hU, ha0, haz, R, hR, hid⟩ := ih (by omega)
    obtain ⟨h, hh, hhom⟩ := homological (d := d) hμ (fun m hm hm' => hres m hm (by omega)) R
    set k := d / 2 with hk
    set c := (homogeneousComponent d R).coeff (resMono k) with hc
    set Rd := homogeneousComponent d R with hRd
    set g : MvPolynomial (Fin 2) ℂ := monomial (resMono k) c with hg
    set Gr := nfPoly a N - C μ * X 0 with hGr
    have hGro : OrdGE 2 Gr := by rw [hGr, ← ha0]; exact ordGE_nfPoly_sub a N
    have hgo : OrdGE d g := ordGE_monomial _ (by rw [degree_resMono]; omega)
    have hak : a k = 0 := haz k (by omega)
    have hupd : nfPoly (Function.update a k c) N = nfPoly a N + g := by
      rw [nfPoly_update a (by omega) c, hak, sub_zero]
    set U' := U - comp h U with hU'
    have hU1 : OrdGE 1 U := by
      have := (ordGE_X 0).add (hU.mono one_le_two)
      rwa [add_sub_cancel] at this
    have hU'o : OrdGE 2 (U' - X 0) := by
      rw [hU', sub_sub, add_comm, ← sub_sub]
      exact hU.sub (hh.comp hU1 |>.mono hd)
    have hU'a : ∀ w, ev U' w = ev U w - ev h (ev U w) := fun w => by rw [hU', ev_sub, ev_comp]
    have hGa : ∀ w, ev (nfPoly a N) w = ev Gr w + μ * w := fun w => by
      rw [hGr, ev_sub, ev_mul, ev_C, ev_X0]; ring
    set X' := comp U' Pf - comp (nfPoly (Function.update a k c) N) U' with hX'
    have hX'a : ∀ z, ev X' z = ev U' (ev Pf z) - ev (nfPoly (Function.update a k c) N) (ev U' z) :=
      fun z => by rw [hX', ev_sub, ev_comp, ev_comp]
    -- the identity of the step
    have key : ∀ z, ev X' z = ev (R - Rd) z - (ev h (ev U (ev Pf z)) - ev h (μ * z)) +
        μ * (ev h (ev U z) - ev h z) +
        (ev Gr (ev U z) - ev Gr (ev U z - ev h (ev U z))) - (ev g (ev U' z) - ev g z) := by
      intro z
      have e1 := hid z
      have e2 := hhom z
      rw [hGa] at e1
      rw [hX'a, hupd, ev_add, hGa, hU'a, hU'a]
      simp only [ev_sub]
      linear_combination e1 + e2
    -- sizes
    have huO : (fun z => ev U z) =O[𝓝 0] fun z => ‖z‖ :=
      (isBigO_ev hU1 hz hz0).congr_right fun z => pow_one _
    have hu0 : Tendsto (fun z => ev U z) (𝓝 0) (𝓝 0) := tendsto_ev hU1 hz0
    have hupfO : (fun z => ev U (ev Pf z)) =O[𝓝 0] fun z => ‖z‖ :=
      ((isBigO_ev hU1 hpfO hpf0).congr_right fun z => pow_one _)
    have hupf0 : Tendsto (fun z => ev U (ev Pf z)) (𝓝 0) (𝓝 0) := tendsto_ev hU1 hpf0
    have hu2 : (fun z => ev U z - z) =O[𝓝 0] fun z => ‖z‖ ^ 2 :=
      (isBigO_ev hU hz hz0).congr_left fun z => by simp
    have hupf2 : (fun z => ev U (ev Pf z) - μ * z) =O[𝓝 0] fun z => ‖z‖ ^ 2 := by
      have h1 : (fun z => ev U (ev Pf z) - ev Pf z) =O[𝓝 0] fun z => ‖z‖ ^ 2 :=
        (isBigO_ev hU hpfO hpf0).congr_left fun z => by simp
      exact (h1.add hpf2).congr_left fun z => by ring
    have hμz : (fun z : ℂ => μ * z) =O[𝓝 0] fun z => ‖z‖ := hz.const_mul_left μ
    have hμz0 : Tendsto (fun z : ℂ => μ * z) (𝓝 0) (𝓝 0) := by
      simpa using hz0.const_mul μ
    have hhu : (fun z => ev h (ev U z)) =O[𝓝 0] fun z => ‖z‖ ^ d := isBigO_ev hh huO hu0
    have hhu0 : Tendsto (fun z => ev h (ev U z)) (𝓝 0) (𝓝 0) :=
      tendsto_ev (hh.mono (by omega)) hu0
    have hu'O : (fun z => ev U z - ev h (ev U z)) =O[𝓝 0] fun z => ‖z‖ :=
      huO.sub (hhu.trans ((Dynamics.isBigO_pow_of_tendsto tendsto_norm_zero
        (by omega : 1 ≤ d)).congr_right fun z => pow_one _))
    have hu'0 : Tendsto (fun z => ev U z - ev h (ev U z)) (𝓝 0) (𝓝 0) := by
      simpa using hu0.sub hhu0
    have hu'2 : (fun z => ev U' z - z) =O[𝓝 0] fun z => ‖z‖ ^ 2 :=
      (isBigO_ev hU'o hz hz0).congr_left fun z => by simp
    have hu'O' : (fun z => ev U' z) =O[𝓝 0] fun z => ‖z‖ := by
      simp_rw [hU'a]; exact hu'O
    have hu'0' : Tendsto (fun z => ev U' z) (𝓝 0) (𝓝 0) := by
      simp_rw [hU'a]; exact hu'0
    have hpd : 1 ≤ d := by omega
    have b0 : (fun z => ev (R - Rd) z) =O[𝓝 0] fun z => ‖z‖ ^ (d + 1) :=
      isBigO_ev hR.sub_homogeneousComponent hz hz0
    have b1 : (fun z => ev h (ev U (ev Pf z)) - ev h (μ * z)) =O[𝓝 0]
        fun z => ‖z‖ ^ (d + 1) := by
      have := isBigO_ev_sub_pow hh hpd hupfO hμz hupf0 hμz0 hupf2
      rwa [show d - 1 + 2 = d + 1 by omega] at this
    have b2 : (fun z => ev h (ev U z) - ev h z) =O[𝓝 0] fun z => ‖z‖ ^ (d + 1) := by
      have := isBigO_ev_sub_pow hh hpd huO hz hu0 hz0 hu2
      rwa [show d - 1 + 2 = d + 1 by omega] at this
    have b3 : (fun z => ev Gr (ev U z) - ev Gr (ev U z - ev h (ev U z))) =O[𝓝 0]
        fun z => ‖z‖ ^ (d + 1) := by
      have := isBigO_ev_sub_pow hGro one_le_two huO hu'O hu0 hu'0
        (hhu.congr_left fun z => by ring)
      rwa [show 2 - 1 + d = d + 1 by omega] at this
    have b4 : (fun z => ev g (ev U' z) - ev g z) =O[𝓝 0] fun z => ‖z‖ ^ (d + 1) := by
      have := isBigO_ev_sub_pow hgo hpd hu'O' hz hu'0' hz0 hu'2
      rwa [show d - 1 + 2 = d + 1 by omega] at this
    have hO : (fun z => ev X' z) =O[𝓝 0] fun z => ‖z‖ ^ (d + 1) := by
      simp_rw [key]
      exact (((b0.sub b1).add (b2.const_mul_left μ)).add b3).sub b4
    obtain ⟨R', hR', hev⟩ := exists_ordGE_of_isBigO hO
    refine ⟨U', Function.update a k c, hU'o, ?_, fun j hj => ?_, R', hR', fun z => ?_⟩
    · rw [Function.update_of_ne (by omega), ha0]
    · by_cases hjk : j = k
      · rw [hjk, Function.update_self, hc]
        exact coeff_resMono_of_even R (by
          rcases Nat.even_or_odd d with he | ho
          · exact he
          · obtain ⟨i, hi⟩ := ho; omega)
      · rw [Function.update_of_ne hjk]; exact haz j (by omega)
    · rw [hev, hX'a]

end NormalForm

/-! ## The radial coefficients of the normal form -/

section Radial

/-- The radial factor as a polynomial, `∑_{k ≤ K} aₖ Xᵏ`. -/
def radPoly (a : ℕ → ℂ) (K : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (K + 1), Polynomial.C (a k) * Polynomial.X ^ k

/-- **The radial coefficients** `ρₘ`: `|ψ(t)|² = ∑ₘ ρₘ tᵐ` for the radial factor `ψ` of the normal
form (`ρₘ = Re ∑_{i + j = m} aᵢ āⱼ`; `ρ₀ = |μ|² = 1`, `ρ₁ = 2 Re(μ̄ c₁)`,
`ρ₂ = |c₁|² + 2 Re(μ̄ c₂)`). -/
def radialCoeff (a : ℕ → ℂ) (K m : ℕ) : ℝ :=
  ((radPoly a K) * (radPoly (fun k => conj (a k)) K)).coeff m |>.re

@[tmio T, powerlib_foundation] theorem coeff_radPoly (a : ℕ → ℂ) (K i : ℕ) :
    (radPoly a K).coeff i = if i ≤ K then a i else 0 := by
  simp only [radPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

@[tmio T, powerlib_foundation] theorem natDegree_radPoly (a : ℕ → ℂ) (K : ℕ) :
    (radPoly a K).natDegree ≤ K := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_radPoly]
  simp only [ite_eq_right_iff]
  omega

@[tmio T, powerlib_foundation] theorem eval_radPoly (a : ℕ → ℂ) (K : ℕ) (t : ℝ) :
    (radPoly a K).eval (t : ℂ) = nfRadial a K t := by
  simp [radPoly, nfRadial, Polynomial.eval_finsetSum]

/-- `|ψ(t)|² = ∑_{m ≤ 2K} ρₘ tᵐ`. -/
@[tmio T, powerlib_foundation] theorem norm_sq_nfRadial (a : ℕ → ℂ) (K : ℕ) (t : ℝ) :
    ‖nfRadial a K t‖ ^ 2 = ∑ m ∈ Finset.range (2 * K + 1), radialCoeff a K m * t ^ m := by
  have hconj : conj (nfRadial a K t) = (radPoly (fun k => conj (a k)) K).eval (t : ℂ) := by
    rw [eval_radPoly, nfRadial, nfRadial, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, Complex.conj_ofReal]
  have hdeg : ((radPoly a K) * (radPoly (fun k => conj (a k)) K)).natDegree < 2 * K + 1 :=
    lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (add_le_add (natDegree_radPoly _ _)
      (natDegree_radPoly _ _))) (by omega)
  have h1 : ((‖nfRadial a K t‖ ^ 2 : ℝ) : ℂ) =
      ((radPoly a K) * (radPoly (fun k => conj (a k)) K)).eval (t : ℂ) := by
    rw [Polynomial.eval_mul, eval_radPoly, ← hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 := congrArg Complex.re h1
  rw [Complex.ofReal_re, Polynomial.eval_eq_sum_range' hdeg, Complex.re_sum] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [radialCoeff, ← Complex.ofReal_pow, Complex.re_mul_ofReal]

@[tmio T, powerlib_foundation] theorem radialCoeff_zero (a : ℕ → ℂ) (K : ℕ) :
    radialCoeff a K 0 = ‖a 0‖ ^ 2 := by
  have h : ((radPoly a K) * (radPoly (fun k => conj (a k)) K)).coeff 0 =
      ((‖a 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_radPoly,
      coeff_radPoly]
    simp only [Nat.zero_le, ite_true]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [radialCoeff, h, Complex.ofReal_re]

/-- `ρ₁ = 2 Re(ā₀ a₁)`, i.e. `2 Re(μ̄ c₁)` for `a₀ = μ`, `a₁ = c₁`: twice the first Lyapunov
coefficient. -/
@[tmio T, powerlib_foundation] theorem radialCoeff_one (a : ℕ → ℂ) {K : ℕ} (hK : 1 ≤ K) :
    radialCoeff a K 1 = 2 * (conj (a 0) * a 1).re := by
  have e : ∀ u v : ℂ, (u * conj v).re = (conj u * v).re := fun u v => by
    rw [← Complex.conj_re (conj u * v), map_mul, Complex.conj_conj, mul_comm]
  rw [radialCoeff, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_radPoly,
    Nat.zero_le, hK, ite_true, Nat.sub_zero, Nat.sub_self, Complex.add_re]
  have h1 : (a 0 * conj (a 1)).re = (conj (a 0) * a 1).re := e _ _
  have h2 : (a 1 * conj (a 0)).re = (conj (a 0) * a 1).re := by rw [mul_comm]
  linarith [h1, h2]

/-- `ρ₂ = |a₁|² + 2 Re(ā₀ a₂)`, i.e. `|c₁|² + 2 Re(μ̄ c₂)`: when the first Lyapunov coefficient
vanishes, the twist `|c₁|²` enters the second radial coefficient. -/
@[tmio T, powerlib_foundation] theorem radialCoeff_two (a : ℕ → ℂ) {K : ℕ} (hK : 2 ≤ K) :
    radialCoeff a K 2 = ‖a 1‖ ^ 2 + 2 * (conj (a 0) * a 2).re := by
  have e : ∀ u v : ℂ, (u * conj v).re = (conj u * v).re := fun u v => by
    rw [← Complex.conj_re (conj u * v), map_mul, Complex.conj_conj, mul_comm]
  have hK1 : 1 ≤ K := by omega
  rw [radialCoeff, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_radPoly,
    Nat.zero_le, hK, hK1, ite_true, Nat.sub_zero, Nat.sub_self, Complex.add_re,
    show 2 - 1 = 1 from rfl]
  have h1 : (a 0 * conj (a 2)).re = (conj (a 0) * a 2).re := e _ _
  have h2 : (a 2 * conj (a 0)).re = (conj (a 0) * a 2).re := by rw [mul_comm]
  have h3 : (a 1 * conj (a 1)).re = ‖a 1‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  linarith [h1, h2, h3]

end Radial

/-! ## A Lyapunov function with a slow decrease of any order -/

section Lyapunov

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- **Slow decrease of a Lyapunov function at any power gives local asymptotic stability.** Let
`a ‖y‖² ≤ V(y) ≤ b ‖y‖²`, `‖F y‖ ≤ L ‖y‖` and `V(F y) ≤ V(y) − c V(y)^p` (`a, c > 0`, `p ≥ 1`) for
`‖y‖ < r`. Then `0` is locally asymptotically stable for `F`: the orbit stays where `V` is small,
and the decreasing values `V(Fᵏ y)` tend to a limit `ℓ` with `ℓ ≤ ℓ − c ℓ^p`, so `ℓ = 0` (the
case `p = 2` is `Map.localAsymptoticStable_of_sq_lyapunov`). -/
@[tmio T, powerlib_foundation] theorem localAsymptoticStable_of_lyapunov_pow {F : ℝⁿ → ℝⁿ}
    {V : ℝⁿ → ℝ} {r a b c L : ℝ} {p : ℕ} (hp : p ≠ 0) (hr : 0 < r) (ha : 0 < a) (hc : 0 < c)
    (hlow : ∀ y, ‖y‖ < r → a * ‖y‖ ^ 2 ≤ V y) (hup : ∀ y, ‖y‖ < r → V y ≤ b * ‖y‖ ^ 2)
    (hstep : ∀ y, ‖y‖ < r → ‖F y‖ ≤ L * ‖y‖)
    (hdec : ∀ y, ‖y‖ < r → V (F y) ≤ V y - c * V y ^ p) : LocalAsymptoticStable F 0 := by
  -- orbits starting where `‖y‖ < δ(m)` stay in `‖·‖ < m`, for every `m ≤ r / (|L| + 1)`
  have hinv : ∀ m : ℝ, 0 < m → m ≤ r / (|L| + 1) → ∀ y : ℝⁿ,
      ‖y‖ < m * Real.sqrt (a / (a + |b|)) → ∀ k : ℕ,
        ‖F^[k] y‖ < m ∧ V (F^[k] y) ≤ V y := by
    intro m hm hmr y hy k
    have hab : 0 < a + |b| := by positivity
    have hs1 : Real.sqrt (a / (a + |b|)) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact (div_le_one hab).mpr (by linarith [abs_nonneg b])
    have hmr' : m ≤ r := hmr.trans (div_le_self hr.le (by linarith [abs_nonneg L]))
    have hy0 : ‖y‖ < m := hy.trans_le (by nlinarith [Real.sqrt_nonneg (a / (a + |b|))])
    have hVy : V y < a * m ^ 2 := by
      have h1 := hup y (hy0.trans_le hmr')
      have h2 : b * ‖y‖ ^ 2 ≤ |b| * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self b) (by positivity)
      have hsq : ‖y‖ ^ 2 < m ^ 2 * (a / (a + |b|)) := by
        have := pow_lt_pow_left₀ hy (norm_nonneg y) (two_ne_zero)
        rwa [mul_pow, Real.sq_sqrt (by positivity)] at this
      have h3 : |b| * ‖y‖ ^ 2 ≤ |b| * (m ^ 2 * (a / (a + |b|))) :=
        mul_le_mul_of_nonneg_left hsq.le (abs_nonneg b)
      have h4 : |b| * (m ^ 2 * (a / (a + |b|))) < a * m ^ 2 := by
        rw [show |b| * (m ^ 2 * (a / (a + |b|))) = a * m ^ 2 * (|b| / (a + |b|)) by
          field_simp]
        have : |b| / (a + |b|) < 1 := (div_lt_one hab).mpr (by linarith)
        have hpos : 0 < a * m ^ 2 := by positivity
        nlinarith
      linarith
    induction k with
    | zero => exact ⟨hy0, le_rfl⟩
    | succ k ih =>
      obtain ⟨hk, hVk⟩ := ih
      rw [Function.iterate_succ_apply']
      have hkr : ‖F^[k] y‖ < r := hk.trans_le hmr'
      have hV1 : V (F (F^[k] y)) ≤ V (F^[k] y) := by
        have := hdec _ hkr
        have : 0 ≤ c * V (F^[k] y) ^ p := mul_nonneg hc.le (pow_nonneg
          ((by positivity : (0 : ℝ) ≤ a * ‖F^[k] y‖ ^ 2).trans (hlow _ hkr)) p)
        linarith
      have hFk : ‖F (F^[k] y)‖ < r := by
        have h1 := hstep _ hkr
        have h2 : L * ‖F^[k] y‖ ≤ |L| * m :=
          (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hk.le (abs_nonneg L))
        have h3 : |L| * m < r := by
          rw [le_div_iff₀ (by positivity)] at hmr; nlinarith [abs_nonneg L]
        linarith
      refine ⟨?_, hV1.trans hVk⟩
      have h1 := hlow _ hFk
      have h2 : a * ‖F (F^[k] y)‖ ^ 2 < a * m ^ 2 := by linarith
      have h3 : ‖F (F^[k] y)‖ ^ 2 < m ^ 2 := lt_of_mul_lt_mul_left h2 ha.le
      exact lt_of_pow_lt_pow_left₀ 2 hm.le h3
  set m₀ := r / (|L| + 1) with hm₀
  have hm₀0 : 0 < m₀ := by positivity
  have hsq0 : 0 < Real.sqrt (a / (a + |b|)) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨fun ε hε => ⟨min ε m₀ * Real.sqrt (a / (a + |b|)), by positivity, fun y hy k => ?_⟩,
    m₀ * Real.sqrt (a / (a + |b|)), by positivity, fun y hy => ?_⟩
  · rw [sub_zero] at hy ⊢
    exact ((hinv (min ε m₀) (lt_min hε hm₀0) (min_le_right _ _) y hy k).1).trans_le
      (min_le_left _ _)
  · rw [sub_zero] at hy
    have hb := hinv m₀ hm₀0 le_rfl y hy
    have hkr : ∀ k, ‖F^[k] y‖ < r := fun k =>
      (hb k).1.trans_le (div_le_self hr.le (by linarith [abs_nonneg L]))
    set d : ℕ → ℝ := fun k => V (F^[k] y) with hd
    have hd0 : ∀ k, 0 ≤ d k := fun k => (by positivity : 0 ≤ a * ‖F^[k] y‖ ^ 2).trans
      (hlow _ (hkr k))
    have hdec' : ∀ k, d (k + 1) ≤ d k - c * d k ^ p := fun k => by
      simp only [hd, Function.iterate_succ_apply']
      exact hdec _ (hkr k)
    have hanti : Antitone d := antitone_nat_of_succ_le fun k => by
      have := hdec' k; have : 0 ≤ c * d k ^ p := mul_nonneg hc.le (pow_nonneg (hd0 k) p)
      linarith
    have hbdd : BddBelow (Set.range d) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hd0 k⟩
    have hlim := tendsto_atTop_ciInf hanti hbdd
    set ℓ := ⨅ k, d k with hℓ
    have hℓ0 : 0 ≤ ℓ := le_ciInf hd0
    have hlim1 : Tendsto (fun k => d (k + 1)) atTop (𝓝 ℓ) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have hlim2 : Tendsto (fun k => d k - c * d k ^ p) atTop (𝓝 (ℓ - c * ℓ ^ p)) :=
      hlim.sub ((hlim.pow p).const_mul c)
    have hle : ℓ ≤ ℓ - c * ℓ ^ p := le_of_tendsto_of_tendsto' hlim1 hlim2 hdec'
    have hℓz : ℓ = 0 := by
      have h1 : c * ℓ ^ p ≤ 0 := by linarith
      have h2 : 0 ≤ ℓ ^ p := pow_nonneg hℓ0 p
      have : ℓ ^ p = 0 := le_antisymm (by
        by_contra h; nlinarith [mul_pos hc (lt_of_not_ge h)]) h2
      exact pow_eq_zero_iff hp |>.mp this
    rw [hℓz] at hlim
    -- `a ‖Fᵏ y‖² ≤ d k → 0`
    have hsq : Tendsto (fun k => ‖F^[k] y‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => by positivity) (fun k => ?_)
        (by simpa using hlim.div_const a)
      rw [le_div_iff₀ ha, mul_comm]
      exact hlow _ (hkr k)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have := hsq.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this


end Lyapunov

/-! ## The verdict at every order -/

section Verdict

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The radial factor near `t = 0`: `|ψ(t)|² = 1 + ρ_M t^M + O(t^{M+1})` when `|a₀| = 1`,
`ρₘ = 0` for `1 ≤ m < M` and `M ≤ 2K`. -/
@[tmio T, powerlib_foundation] theorem isBigO_norm_sq_nfRadial {a : ℕ → ℂ} {K M : ℕ}
    (ha0 : ‖a 0‖ = 1) (hM : 1 ≤ M) (hMK : M < 2 * K + 1)
    (hρ : ∀ m, 1 ≤ m → m < M → radialCoeff a K m = 0) :
    (fun t : ℝ => ‖nfRadial a K t‖ ^ 2 - 1 - radialCoeff a K M * t ^ M) =O[𝓝 0]
      fun t => t ^ (M + 1) := by
  have hsplit : ∀ t : ℝ, ‖nfRadial a K t‖ ^ 2 - 1 - radialCoeff a K M * t ^ M =
      ∑ m ∈ Finset.Ico (M + 1) (2 * K + 1), radialCoeff a K m * t ^ m := by
    intro t
    rw [norm_sq_nfRadial, ← Finset.sum_range_add_sum_Ico _ (by omega : M + 1 ≤ 2 * K + 1),
      Finset.sum_range_succ, Finset.sum_eq_single 0]
    · rw [radialCoeff_zero, ha0]; ring
    · intro m hm hm0
      rw [hρ m (by omega) (Finset.mem_range.mp hm), zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  simp_rw [hsplit]
  refine IsBigO.fun_sum (fun m hm => ?_)
  have hm' := (Finset.mem_Ico.mp hm).1
  exact ((Dynamics.isBigO_pow_of_tendsto tendsto_id hm').const_mul_left _)

/-- **The first nonvanishing radial coefficient of a normal form decides.** Let `F : ℝ² → ℝ²`
with `F(x) = O(‖x‖)`, a near-identity polynomial change `U` (`U − z` of order two) and the normal
form `G = nfPoly a K` (`a₀ = μ`, `|μ| = 1`) with `U(F(x)) − G(U(x)) = O(‖x‖^{N+1})` in the complex
coordinate. Let `ρₘ = radialCoeff a K m` vanish for `1 ≤ m < M`, `2M + 1 ≤ N`. Then `ρ_M < 0` ⇒
`0` is locally asymptotically stable and `ρ_M > 0` ⇒ unstable: `V = |U(x)|²` satisfies
`V(F x) = V + ρ_M V^{M+1} + o(V^{M+1})` (`localAsymptoticStable_of_lyapunov_pow`,
`Map.unstable_of_add_pow_le`). -/
@[tmio T, powerlib_foundation] theorem neimarkSacker_of_normalForm {F : ℝ² → ℝ²} {μ : ℂ}
    (hμ : ‖μ‖ = 1) {U : MvPolynomial (Fin 2) ℂ} (hU : OrdGE 2 (U - X 0)) {a : ℕ → ℂ} {K : ℕ}
    (ha0 : a 0 = μ) {N : ℕ} (hstep : F =O[𝓝 0] fun x => ‖x‖)
    (hconj : (fun x : ℝ² => ev U (Map.cplx (F x)) - ev (nfPoly a K) (ev U (Map.cplx x)))
      =O[𝓝 0] fun x => ‖x‖ ^ (N + 1))
    {M : ℕ} (hM : 1 ≤ M) (hMN : 2 * M + 1 ≤ N)
    (hρ : ∀ m, 1 ≤ m → m < M → radialCoeff a K m = 0) :
    (radialCoeff a K M < 0 → Map.LocalAsymptoticStable F 0) ∧
      (0 < radialCoeff a K M → Map.Unstable F 0) := by
  set ρ := radialCoeff a K M with hρdef
  set u : ℝ² → ℂ := fun x => ev U (Map.cplx x) with hudef
  set V : ℝ² → ℝ := fun x => ‖u x‖ ^ 2 with hVdef
  have hc : (fun x : ℝ² => Map.cplx x) =O[𝓝 0] fun x => ‖x‖ :=
    IsBigO.of_bound 1 (Eventually.of_forall fun x => by rw [Map.norm_cplx, norm_norm, one_mul])
  have hc0 : Tendsto (fun x : ℝ² => Map.cplx x) (𝓝 0) (𝓝 0) := by
    have := hc.trans_tendsto (tendsto_norm_zero (E := ℝ²))
    exact this
  have hU1 : OrdGE 1 U := by
    have := (ordGE_X 0).add (hU.mono one_le_two)
    rwa [add_sub_cancel] at this
  have hu2 : (fun x => u x - Map.cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2 :=
    (isBigO_ev hU hc hc0).congr_left fun x => by simp [hudef]
  have huO : u =O[𝓝 0] fun x => ‖x‖ := (isBigO_ev hU1 hc hc0).congr_right fun x => pow_one _
  have hu0 : Tendsto u (𝓝 0) (𝓝 0) := tendsto_ev hU1 hc0
  -- `‖x‖/2 ≤ ‖u x‖ ≤ 2 ‖x‖` near `0`
  have hclose : ∀ᶠ x in 𝓝 (0 : ℝ²), ‖u x - Map.cplx x‖ ≤ (1 / 2) * ‖x‖ := by
    have := (hu2.trans_isLittleO (isLittleO_norm_pow_id (E' := ℝ²) (n := 2) (by norm_num)))
    have h := this.bound (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [h] with x hx
    exact hx
  have hVlow : ∀ᶠ x in 𝓝 (0 : ℝ²), (1 / 4) * ‖x‖ ^ 2 ≤ V x := by
    filter_upwards [hclose] with x hx
    have h1 : ‖x‖ - (1 / 2) * ‖x‖ ≤ ‖u x‖ := by
      have := norm_sub_norm_le (Map.cplx x) (u x)
      rw [Map.norm_cplx, norm_sub_rev] at this
      linarith
    have h2 : 0 ≤ ‖x‖ - (1 / 2) * ‖x‖ := by linarith [norm_nonneg x]
    have := pow_le_pow_left₀ h2 h1 2
    simp only [hVdef]
    nlinarith
  have hVup : ∀ᶠ x in 𝓝 (0 : ℝ²), V x ≤ 4 * ‖x‖ ^ 2 := by
    filter_upwards [hclose] with x hx
    have h1 : ‖u x‖ ≤ 2 * ‖x‖ := by
      have := norm_le_insert' (u x) (Map.cplx x)
      rw [Map.norm_cplx] at this
      linarith [norm_nonneg x]
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    simp only [hVdef]
    nlinarith
  have hVnn : ∀ x, 0 ≤ V x := fun x => by simp only [hVdef]; positivity
  have hV0 : Tendsto V (𝓝 0) (𝓝 0) := by
    simpa [hVdef] using (hu0.norm.pow 2)
  have hVO : V =O[𝓝 0] fun x => ‖x‖ ^ 2 :=
    (huO.norm_left.pow 2).congr_left fun x => by simp [hVdef]
  -- the defect `D = V(F x) − V − ρ V^{M+1}`
  have hmain : ∀ hMK : M < 2 * K + 1, (fun x => V (F x) - V x - ρ * V x ^ (M + 1)) =o[𝓝 0]
      fun x => V x ^ (M + 1) := by
    intro hMK
    have hrad := (isBigO_norm_sq_nfRadial (by rw [ha0, hμ]) hM hMK hρ).comp_tendsto hV0
    -- `‖G(u)‖² − V − ρ V^{M+1} = O(V^{M+2})`
    have hG : (fun x => ‖ev (nfPoly a K) (u x)‖ ^ 2 - V x - ρ * V x ^ (M + 1)) =O[𝓝 0]
        fun x => ‖x‖ ^ (2 * M + 4) := by
      have e : ∀ x, ‖ev (nfPoly a K) (u x)‖ ^ 2 - V x - ρ * V x ^ (M + 1) =
          V x * (‖nfRadial a K (V x)‖ ^ 2 - 1 - ρ * V x ^ M) := fun x => by
        rw [ev_nfPoly, norm_mul, mul_pow]; simp only [hVdef]; ring
      simp_rw [e]
      refine (hVO.mul (hrad.trans ((hVO.pow (M + 1))))).congr_right fun x => ?_
      ring
    -- `V(F x) − ‖G(u)‖² = O(‖x‖^{N+2})`
    have hGu : (fun x => ev (nfPoly a K) (u x)) =O[𝓝 0] fun x => ‖x‖ :=
      (isBigO_ev (ordGE_one_nfPoly a K) huO hu0).congr_right fun x => pow_one _
    have hE := hconj
    have hFG : (fun x => V (F x) - ‖ev (nfPoly a K) (u x)‖ ^ 2) =O[𝓝 0]
        fun x => ‖x‖ ^ (N + 1) * ‖x‖ := by
      have hb : ∀ x, ‖V (F x) - ‖ev (nfPoly a K) (u x)‖ ^ 2‖ ≤
          ‖u (F x) - ev (nfPoly a K) (u x)‖ *
            (2 * ‖ev (nfPoly a K) (u x)‖ + ‖u (F x) - ev (nfPoly a K) (u x)‖) := fun x => by
        set g := ev (nfPoly a K) (u x)
        set w := u (F x)
        have h1 : |‖w‖ - ‖g‖| ≤ ‖w - g‖ := abs_norm_sub_norm_le w g
        have h2 : ‖w‖ + ‖g‖ ≤ 2 * ‖g‖ + ‖w - g‖ := by
          have := norm_le_insert' w g; linarith
        rw [Real.norm_eq_abs, show V (F x) - ‖g‖ ^ 2 = (‖w‖ - ‖g‖) * (‖w‖ + ‖g‖) by
          simp only [hVdef, w]; ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖w‖ + ‖g‖)]
        exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
      have hEO : (fun x : ℝ² => ‖u (F x) - ev (nfPoly a K) (u x)‖) =O[𝓝 0] fun x => ‖x‖ :=
        hE.norm_left.trans ((Dynamics.isBigO_pow_of_tendsto tendsto_norm_zero
          (by omega : 1 ≤ N + 1)).congr_right fun x => pow_one _)
      refine (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)).trans
        (hE.norm_left.mul ((hGu.norm_left.const_mul_left 2).add hEO))
      rw [one_mul]
      exact (hb x).trans (Real.le_norm_self _)
    have hD : (fun x => V (F x) - V x - ρ * V x ^ (M + 1)) =O[𝓝 0]
        fun x => ‖x‖ ^ (2 * M + 3) := by
      have h1 : (fun x : ℝ² => ‖x‖ ^ (N + 1) * ‖x‖) =O[𝓝 0]
          fun x => ‖x‖ ^ (2 * M + 3) :=
        (Dynamics.isBigO_pow_of_tendsto tendsto_norm_zero
          (by omega : 2 * M + 3 ≤ N + 1 + 1)).congr_left fun x => by ring
      have h2 : (fun x : ℝ² => ‖x‖ ^ (2 * M + 4)) =O[𝓝 0] fun x => ‖x‖ ^ (2 * M + 3) :=
        Dynamics.isBigO_pow_of_tendsto tendsto_norm_zero (by omega)
      exact ((hFG.trans h1).add (hG.trans h2)).congr_left fun x => by ring
    have hlow : (fun x : ℝ² => ‖x‖ ^ (2 * M + 2)) =O[𝓝 0] fun x => V x ^ (M + 1) := by
      refine IsBigO.of_bound (4 ^ (M + 1)) ?_
      filter_upwards [hVlow] with x hx
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        show 2 * M + 2 = 2 * (M + 1) by ring, pow_mul]
      have : ‖x‖ ^ 2 ≤ 4 * V x := by linarith
      calc (‖x‖ ^ 2) ^ (M + 1) ≤ (4 * V x) ^ (M + 1) :=
            pow_le_pow_left₀ (by positivity) this _
        _ = 4 ^ (M + 1) * V x ^ (M + 1) := by rw [mul_pow]
    exact (hD.trans_isLittleO (isLittleO_norm_pow_norm_pow (E' := ℝ²) (by omega))).trans_isBigO
      hlow
  obtain ⟨L, hL⟩ := hstep.bound
  have hstep' : ∀ᶠ x in 𝓝 (0 : ℝ²), ‖F x‖ ≤ L * ‖x‖ := by
    filter_upwards [hL] with x hx; rwa [norm_norm] at hx
  have hMK_of : ρ ≠ 0 → M < 2 * K + 1 := by
    intro hne
    by_contra h
    apply hne
    rw [hρdef, radialCoeff, Polynomial.coeff_eq_zero_of_natDegree_lt, Complex.zero_re]
    exact lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (add_le_add
      (natDegree_radPoly _ _) (natDegree_radPoly _ _))) (by omega)
  refine ⟨fun hneg => ?_, fun hpos => ?_⟩
  · have hD := (hmain (hMK_of hneg.ne)).bound (by linarith : (0 : ℝ) < -ρ / 2)
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ²), (1 / 4) * ‖x‖ ^ 2 ≤ V x ∧ V x ≤ 4 * ‖x‖ ^ 2 ∧
        ‖F x‖ ≤ L * ‖x‖ ∧ V (F x) ≤ V x - (-ρ / 2) * V x ^ (M + 1) := by
      filter_upwards [hVlow, hVup, hstep', hD] with x h1 h2 h3 h4
      refine ⟨h1, h2, h3, ?_⟩
      rw [Real.norm_of_nonneg (pow_nonneg (hVnn x) _), Real.norm_eq_abs] at h4
      have := (abs_le.mp h4).2
      nlinarith
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hb : ∀ y : ℝ², ‖y‖ < r → _ := fun y hy => hball (by rwa [dist_zero_right])
    exact localAsymptoticStable_of_lyapunov_pow (p := M + 1) (by omega) hr
      (by norm_num : (0 : ℝ) < 1 / 4) (by linarith : (0 : ℝ) < -ρ / 2)
      (fun y hy => (hb y hy).1) (fun y hy => (hb y hy).2.1) (fun y hy => (hb y hy).2.2.1)
      (fun y hy => (hb y hy).2.2.2)
  · have hD := (hmain (hMK_of hpos.ne')).bound (by linarith : (0 : ℝ) < ρ / 2)
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ²), (1 / 4) * ‖x‖ ^ 2 ≤ V x ∧ V x ≤ 4 * ‖x‖ ^ 2 ∧
        V x + (ρ / 2) * V x ^ (M + 1) ≤ V (F x) := by
      filter_upwards [hVlow, hVup, hD] with x h1 h2 h4
      refine ⟨h1, h2, ?_⟩
      rw [Real.norm_of_nonneg (pow_nonneg (hVnn x) _), Real.norm_eq_abs] at h4
      have := (abs_le.mp h4).1
      nlinarith
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hb : ∀ y : ℝ², ‖y‖ < r → _ := fun y hy => hball (by rwa [dist_zero_right])
    refine Map.unstable_of_add_pow_le (V := V) (B := 4 * r ^ 2) (m := M + 1) hr
      (by linarith : (0 : ℝ) < ρ / 2) (fun y hy => ?_) (fun y hy _ => (hb y (by
        rwa [sub_zero] at hy)).2.2) fun δ hδ => ?_
    · rw [sub_zero] at hy
      exact (hb y hy).2.1.trans (by gcongr)
    · set s := min δ r / 2 with hs
      have hs0 : 0 < s := by positivity
      set y : ℝ² := EuclideanSpace.single 0 s with hy
      have hny : ‖y‖ = s := by simp [hy, hs0.le]
      have hsr : s < r := by
        have := min_le_right δ r; rw [hs]; linarith
      refine ⟨y, by rw [sub_zero, hny]; have := min_le_left δ r; rw [hs]; linarith, ?_⟩
      have := (hb y (by rw [hny]; exact hsr)).1
      rw [hny] at this
      nlinarith [sq_pos_of_pos hs0]

/-- **A pair `e^{±iθ}` at every order: the first nonvanishing radial coefficient decides.** Let
`F : ℝ² → ℝ²` have, in the complex coordinate, the expansion
`cplx (F x) = Pf(cplx x) + O(‖x‖^{N+1})` with a polynomial `Pf(z, z̄) = μ z + O(|z|²)`,
`|μ| = 1`, `μᵐ ≠ 1` for `1 ≤ m ≤ N + 1`. Then there are a near-identity polynomial change `U`
and the normal-form coefficients `a₀ = μ, a₁ = c₁, a₂ = c₂, …` (`aₖ = 0` for `2k + 1 > N`) with
`U ∘ Pf = G ∘ U + O(|z|^{N+1})`, `G(w) = ∑ aₖ w^{k+1} w̄ᵏ` (`exists_normalForm`); and for every
normal form supplied by the caller, `U` near the identity, `a₀ = μ`,
`U ∘ Pf = nfPoly a K ∘ U + O(|z|^{N+1})`, and every `M` with `2M + 1 ≤ N` whose lower radial
coefficients `ρ₁, …, ρ_{M−1}` (`ρᵢ = radialCoeff a K i`) vanish: `ρ_M < 0` ⇒ locally
asymptotically stable, `ρ_M > 0` ⇒ unstable (`neimarkSacker_of_normalForm`). -/
@[tmio T, powerlib_foundation] theorem neimarkSacker_higher {F : ℝ² → ℝ²} {μ : ℂ}
    (hμ : ‖μ‖ = 1) {N : ℕ} (hN : 1 ≤ N) (hres : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → μ ^ m ≠ 1)
    {Pf : MvPolynomial (Fin 2) ℂ} (hPf : OrdGE 2 (Pf - C μ * X 0))
    (hF : (fun x : ℝ² => Map.cplx (F x) - ev Pf (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ (N + 1)) :
    (∃ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ), OrdGE 2 (U - X 0) ∧ a 0 = μ ∧
      (∀ k, N ≤ 2 * k → a k = 0) ∧
      (fun z => ev U (ev Pf z) - ev (nfPoly a N) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1))) ∧
    ∀ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ) (K : ℕ), OrdGE 2 (U - X 0) → a 0 = μ →
      (fun z => ev U (ev Pf z) - ev (nfPoly a K) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1)) →
      ∀ M : ℕ, 1 ≤ M → 2 * M + 1 ≤ N → (∀ m, 1 ≤ m → m < M → radialCoeff a K m = 0) →
        (radialCoeff a K M < 0 → Map.LocalAsymptoticStable F 0) ∧
          (0 < radialCoeff a K M → Map.Unstable F 0) := by
  refine ⟨?_, fun U a K hU ha0 hconjP M hM hMN hρ => ?_⟩
  · obtain ⟨U, a, hU, ha0, haz, R, hR, hid⟩ := exists_normalForm hμ hN hres hPf
    have hz : (fun z : ℂ => z) =O[𝓝 0] fun z => ‖z‖ := (isBigO_refl _ _).norm_right
    have hRO : (fun z => ev R z) =O[𝓝 0] fun z => ‖z‖ ^ (N + 1) := isBigO_ev hR hz tendsto_id
    exact ⟨U, a, hU, ha0, haz, by simp_rw [hid]; exact hRO⟩
  have hPf1 : OrdGE 1 Pf := by
    have := ((ordGE_X 0).C_mul μ).add (hPf.mono one_le_two)
    rwa [add_sub_cancel] at this
  have hU1 : OrdGE 1 U := by
    have := (ordGE_X 0).add (hU.mono one_le_two)
    rwa [add_sub_cancel] at this
  have hc : (fun x : ℝ² => Map.cplx x) =O[𝓝 0] fun x => ‖x‖ :=
    IsBigO.of_bound 1 (Eventually.of_forall fun x => by rw [Map.norm_cplx, norm_norm, one_mul])
  have hc0 : Tendsto (fun x : ℝ² => Map.cplx x) (𝓝 0) (𝓝 0) :=
    hc.trans_tendsto (tendsto_norm_zero (E := ℝ²))
  have hPc : (fun x : ℝ² => ev Pf (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ :=
    (isBigO_ev hPf1 hc hc0).congr_right fun x => pow_one _
  have hPc0 : Tendsto (fun x : ℝ² => ev Pf (Map.cplx x)) (𝓝 0) (𝓝 0) := tendsto_ev hPf1 hc0
  have hFO' : (fun x : ℝ² => Map.cplx (F x)) =O[𝓝 0] fun x => ‖x‖ :=
    (hF.trans ((Dynamics.isBigO_pow_of_tendsto tendsto_norm_zero (by omega : 1 ≤ N + 1)).congr_right
      fun x => pow_one _)).add hPc |>.congr_left fun x => sub_add_cancel _ _
  have hFO : F =O[𝓝 0] fun x => ‖x‖ :=
    (IsBigO.of_bound 1 (Eventually.of_forall fun x => by rw [← Map.norm_cplx, one_mul])).trans
      hFO'
  have hFc0 : Tendsto (fun x : ℝ² => Map.cplx (F x)) (𝓝 0) (𝓝 0) :=
    hFO'.trans_tendsto (tendsto_norm_zero (E := ℝ²))
  have hconj : (fun x : ℝ² => ev U (Map.cplx (F x)) - ev (nfPoly a K) (ev U (Map.cplx x)))
      =O[𝓝 0] fun x => ‖x‖ ^ (N + 1) := by
    have h1 := isBigO_ev_sub_pow hU1 le_rfl hFO' hPc hFc0 hPc0 hF
    rw [show 1 - 1 + (N + 1) = N + 1 by omega] at h1
    have h2 : (fun x : ℝ² => ev U (ev Pf (Map.cplx x)) - ev (nfPoly a K) (ev U (Map.cplx x)))
        =O[𝓝 0] fun x => ‖x‖ ^ (N + 1) :=
      (hconjP.comp_tendsto hc0).trans (IsBigO.of_bound 1 (Eventually.of_forall fun x => by
        simp [Map.norm_cplx]))
    refine (h1.add h2).congr_left fun x => ?_
    ring
  exact neimarkSacker_of_normalForm hμ hU ha0 hFO hconj hM hMN hρ

/-- **The second Lyapunov coefficient.** Under the hypotheses of `neimarkSacker_higher` with
`N ≥ 5` (non-resonance up to `μ⁶`), with the normal-form coefficients `c₁ = a₁`, `c₂ = a₂`:
`Re(μ̄ c₁) < 0` ⇒ stable, `> 0` ⇒ unstable; and when `Re(μ̄ c₁) = 0` the second coefficient
`ℓ₂ = Re(μ̄ c₂) + |c₁|²/2` (`ρ₂ = 2 ℓ₂`, `radialCoeff_two`) decides: `ℓ₂ < 0` ⇒ locally
asymptotically stable, `ℓ₂ > 0` ⇒ unstable. Not `Re(μ̄ c₂)` alone: the twist `|c₁|²` of a
vanishing first coefficient pushes outwards (`ns_second_coeff_correction`). -/
@[tmio T, powerlib_foundation] theorem neimarkSacker_second {F : ℝ² → ℝ²} {μ : ℂ}
    (hμ : ‖μ‖ = 1) {N : ℕ} (hN : 5 ≤ N) (hres : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → μ ^ m ≠ 1)
    {Pf : MvPolynomial (Fin 2) ℂ} (hPf : OrdGE 2 (Pf - C μ * X 0))
    (hF : (fun x : ℝ² => Map.cplx (F x) - ev Pf (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ (N + 1)) :
    ∃ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ), OrdGE 2 (U - X 0) ∧ a 0 = μ ∧
      (fun z => ev U (ev Pf z) - ev (nfPoly a N) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1)) ∧
      ((conj μ * a 1).re < 0 → Map.LocalAsymptoticStable F 0) ∧
      (0 < (conj μ * a 1).re → Map.Unstable F 0) ∧
      ((conj μ * a 1).re = 0 → (conj μ * a 2).re + ‖a 1‖ ^ 2 / 2 < 0 →
        Map.LocalAsymptoticStable F 0) ∧
      ((conj μ * a 1).re = 0 → 0 < (conj μ * a 2).re + ‖a 1‖ ^ 2 / 2 → Map.Unstable F 0) := by
  obtain ⟨⟨U, a, hU, ha0, -, hconj⟩, hv'⟩ := neimarkSacker_higher hμ (by omega) hres hPf hF
  have hv := hv' U a N hU ha0 hconj
  have h1 : radialCoeff a N 1 = 2 * (conj μ * a 1).re := by
    rw [radialCoeff_one a (by omega), ha0]
  have h2 : radialCoeff a N 2 = 2 * ((conj μ * a 2).re + ‖a 1‖ ^ 2 / 2) := by
    rw [radialCoeff_two a (by omega), ha0]; ring
  have v1 := hv 1 le_rfl (by omega) (fun m hm hm1 => absurd hm1 (by omega))
  refine ⟨U, a, hU, ha0, hconj, fun h => v1.1 (by rw [h1]; linarith),
    fun h => v1.2 (by rw [h1]; linarith), fun h0 h => ?_, fun h0 h => ?_⟩
  · have v2 := hv 2 (by norm_num) (by omega) (fun m hm hm2 => by
      rw [show m = 1 by omega, h1, h0, mul_zero])
    exact v2.1 (by rw [h2]; linarith)
  · have v2 := hv 2 (by norm_num) (by omega) (fun m hm hm2 => by
      rw [show m = 1 by omega, h1, h0, mul_zero])
    exact v2.2 (by rw [h2]; linarith)

/-! ## Examples: the correction of `Re(μ̄ c₂)` and the flat case -/

/-- The normal-form coefficients `(μ, i μ, −μ/4, 0, …)`. -/
def twistCoeff (μ : ℂ) : ℕ → ℂ
  | 0 => μ
  | 1 => Complex.I * μ
  | 2 => -μ / 4
  | _ => 0

/-- The planar map `z ↦ μ z (1 + i |z|² − |z|⁴/4)`, already in normal form with `c₁ = i μ`,
`c₂ = −μ/4`. -/
def twistExample (μ : ℂ) (x : ℝ²) : ℝ² :=
  Map.ofCplx (μ * Map.cplx x * (1 + Complex.I * ((‖x‖ ^ 2 : ℝ) : ℂ) - ((‖x‖ ^ 4 / 4 : ℝ) : ℂ)))

/-- **The correction: `Re(μ̄ c₂) < 0` with `Re(μ̄ c₁) = 0` does not give stability.** The map
`z ↦ μ z (1 + i|z|² − |z|⁴/4)` (`|μ| = 1`) is its own normal form
(`cplx (F x) = G(cplx x)`, `G = nfPoly a 2`, `a = (μ, i μ, −μ/4)`), has `Re(μ̄ c₁) = 0` and
`Re(μ̄ c₂) = −1/4 < 0`, and is unstable: `ρ₂ = |c₁|² + 2 Re(μ̄ c₂) = 1/2 > 0`
(`|F(z)|² = |z|² (1 + |z|⁴/2 + |z|⁸/16)`). -/
@[tmio T, powerlib_foundation] theorem ns_second_coeff_correction {μ : ℂ} (hμ : ‖μ‖ = 1) :
    (∀ x : ℝ², Map.cplx (twistExample μ x) = ev (nfPoly (twistCoeff μ) 2) (Map.cplx x)) ∧
    (conj μ * twistCoeff μ 1).re = 0 ∧ (conj μ * twistCoeff μ 2).re = -1 / 4 ∧
    radialCoeff (twistCoeff μ) 2 2 = 1 / 2 ∧
    Map.Unstable (twistExample μ) 0 := by
  have hμc : conj μ * μ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  refine ⟨fun x => ?_, ?_, ?_, ?_, ?_⟩
  · rw [twistExample, Map.cplx_ofCplx, ev_nfPoly, nfRadial, Map.norm_cplx]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, twistCoeff]
    push_cast
    ring
  · show (conj μ * (Complex.I * μ)).re = 0
    rw [mul_comm Complex.I, ← mul_assoc, hμc, one_mul, Complex.I_re]
  · show (conj μ * (-μ / 4)).re = -1 / 4
    rw [mul_div_assoc', mul_neg, hμc]; norm_num
  · rw [radialCoeff_two _ le_rfl]
    show ‖Complex.I * μ‖ ^ 2 + 2 * (conj μ * (-μ / 4)).re = 1 / 2
    rw [norm_mul, Complex.norm_I, hμ, mul_div_assoc', mul_neg, hμc]
    norm_num
  · refine Map.unstable_of_norm_add_pow_le (by norm_num : 0 < 2) (r := 1) (c := 1 / 8) (m := 5)
      one_pos (by norm_num) fun y hy => ?_
    rw [sub_zero] at hy ⊢
    rw [sub_zero, twistExample, Map.norm_ofCplx, norm_mul, norm_mul, hμ, one_mul, Map.norm_cplx]
    set t := ‖y‖ with ht
    have ht0 : 0 ≤ t := norm_nonneg y
    set w : ℂ := 1 + Complex.I * ((t ^ 2 : ℝ) : ℂ) - ((t ^ 4 / 4 : ℝ) : ℂ) with hw
    have hw2 : ‖w‖ ^ 2 = (1 - t ^ 4 / 4) ^ 2 + (t ^ 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [hw, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
        Complex.add_im, Complex.one_im, Complex.mul_im]
      ring
    have hle : (1 + (t ^ 2) ^ 2 / 8) ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [hw2]; nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), pow_nonneg ht0 4, pow_nonneg ht0 8]
    have hw1 : 1 + (t ^ 2) ^ 2 / 8 ≤ ‖w‖ :=
      le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg w) hle
    calc t + 1 / 8 * t ^ 5 = t * (1 + (t ^ 2) ^ 2 / 8) := by ring
      _ ≤ t * ‖w‖ := mul_le_mul_of_nonneg_left hw1 ht0

/-- The flat perturbations of the rotation, `z ↦ μ z (1 + σ e^{−1/|z|²})`
(`expNegInvGlue s = e^{−1/s}` for `s > 0`). -/
def flatNS (μ : ℂ) (σ : ℝ) : ℝ² → ℝ² := Map.nsExample μ fun s => 1 + σ * expNegInvGlue (s ^ 2)

/-- `e^{−1/s} ≤ N! sᴺ` for `s ≥ 0`. -/
@[tmio T, powerlib_foundation] theorem expNegInvGlue_le_pow (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    expNegInvGlue s ≤ N.factorial * s ^ N := by
  rcases hs.lt_or_eq with hpos | h0
  · have hψe : expNegInvGlue s = Real.exp (-s⁻¹) := by
      simp only [expNegInvGlue, not_le.mpr hpos, ite_false]
    have hexp := Real.pow_div_factorial_le_exp _ (inv_pos.mpr hpos).le N
    have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    rw [hψe, Real.exp_neg]
    have hinv : (Real.exp s⁻¹)⁻¹ ≤ (s⁻¹ ^ N / N.factorial)⁻¹ :=
      inv_anti₀ (by positivity) hexp
    refine hinv.trans (le_of_eq ?_)
    rw [inv_div, inv_pow, div_inv_eq_mul]
  · rw [← h0, expNegInvGlue.zero]
    positivity

/-- **The flat jet.** `cplx (F_σ x) = μ cplx x + O(‖x‖^{N+1})` for every `N`:
`‖cplx (F_σ x) − μ cplx x‖ ≤ |σ| N! ‖x‖^{N+1}` on `‖x‖ ≤ 1`. -/
@[tmio T, powerlib_foundation] theorem flatNS_jet {μ : ℂ} (hμ : ‖μ‖ = 1) (σ : ℝ) (N : ℕ)
    (x : ℝ²) (hx : ‖x‖ ≤ 1) :
    ‖Map.cplx (flatNS μ σ x) - ev (C μ * X 0) (Map.cplx x)‖ ≤
      |σ| * N.factorial * ‖x‖ ^ (N + 1) := by
  rw [flatNS, Map.nsExample, Map.cplx_ofCplx, ev_mul, ev_C, ev_X0]
  have e : μ * Map.cplx x * ((1 + σ * expNegInvGlue (‖x‖ ^ 2) : ℝ) : ℂ) - μ * Map.cplx x =
      μ * Map.cplx x * ((σ * expNegInvGlue (‖x‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
  rw [e, norm_mul, norm_mul, hμ, one_mul, Map.norm_cplx, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (expNegInvGlue.nonneg _)]
  have hb := expNegInvGlue_le_pow N (sq_nonneg ‖x‖)
  have hpow : ‖x‖ * (‖x‖ ^ 2) ^ N ≤ ‖x‖ ^ (N + 1) := by
    rw [← pow_mul, ← pow_succ']
    exact pow_le_pow_of_le_one (norm_nonneg x) hx (by omega)
  calc ‖x‖ * (|σ| * expNegInvGlue (‖x‖ ^ 2)) ≤ ‖x‖ * (|σ| * (N.factorial * (‖x‖ ^ 2) ^ N)) := by
        gcongr
    _ = |σ| * N.factorial * (‖x‖ * (‖x‖ ^ 2) ^ N) := by ring
    _ ≤ |σ| * N.factorial * ‖x‖ ^ (N + 1) := by gcongr

/-- The rotation is its own normal form at every order, with vanishing radial coefficients
`ρₘ = 0` (`m ≥ 1`). -/
@[tmio T, powerlib_foundation] theorem radialCoeff_rotation (μ : ℂ) (N m : ℕ) (hm : 1 ≤ m) :
    radialCoeff (fun k => if k = 0 then μ else 0) N m = 0 := by
  rw [radialCoeff, Polynomial.coeff_mul, Finset.sum_eq_zero, Complex.zero_re]
  intro x hx
  rw [Finset.mem_antidiagonal] at hx
  rw [coeff_radPoly, coeff_radPoly]
  by_cases h1 : x.1 = 0
  · have h2 : x.2 ≠ 0 := by omega
    simp [h2]
  · simp [h1]

@[tmio T, powerlib_foundation] theorem norm_flatNS {μ : ℂ} (hμ : ‖μ‖ = 1) {σ : ℝ}
    (hσ : |σ| ≤ 1) (y : ℝ²) :
    ‖flatNS μ σ y‖ = (1 + σ * expNegInvGlue (‖y‖ ^ 2)) * ‖y‖ := by
  rw [flatNS, Map.norm_nsExample hμ, mul_comm]
  have h0 := expNegInvGlue.nonneg (‖y‖ ^ 2)
  have h1 := expNegInvGlue_lt_one (‖y‖ ^ 2)
  have hpos : 0 ≤ 1 + σ * expNegInvGlue (‖y‖ ^ 2) := by
    have : -1 ≤ σ := (abs_le.mp hσ).1
    nlinarith
  rw [abs_of_nonneg hpos]

/-- **A flat radial jet leaves the complex pair undecided.** The smooth maps
`F_σ(z) = μ z (1 + σ e^{−1/|z|²})` (`|μ| = 1`) have the jet `μ z` to every order
(`flatNS_jet`), hence the normal form `w ↦ μ w` with every radial coefficient `0`
(`radialCoeff_rotation`) at every order `N`, while `F₋₁` is locally asymptotically stable and
`F₁` unstable: the first-nonvanishing-coefficient rule of `neimarkSacker_higher` cannot be
completed by any finite order. -/
@[tmio T, powerlib_foundation] theorem flat_ns_undecided {μ : ℂ} (hμ : ‖μ‖ = 1) :
    (∀ (σ : ℝ) (N : ℕ) (x : ℝ²), ‖x‖ ≤ 1 →
      ‖Map.cplx (flatNS μ σ x) - ev (C μ * X 0) (Map.cplx x)‖ ≤
        |σ| * N.factorial * ‖x‖ ^ (N + 1)) ∧
    (∀ N m : ℕ, 1 ≤ m → radialCoeff (fun k => if k = 0 then μ else 0) N m = 0) ∧
    Map.LocalAsymptoticStable (flatNS μ (-1)) 0 ∧ Map.Unstable (flatNS μ 1) 0 := by
  refine ⟨fun σ N x hx => flatNS_jet hμ σ N x hx, fun N m hm => radialCoeff_rotation μ N m hm,
    ?_, ?_⟩
  · have hc : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 0)).continuous
    refine Map.localAsymptoticStable_of_norm_le_sub (r := 1)
      (ω := fun t => t * expNegInvGlue (t ^ 2)) one_pos
      (continuous_id.mul (hc.comp (continuous_pow 2)))
      (fun t ht => mul_nonneg ht (expNegInvGlue.nonneg _))
      (fun t ht => mul_pos ht (expNegInvGlue.pos_of_pos (by positivity))) fun y _ => ?_
    rw [sub_zero, sub_zero, norm_flatNS hμ (by norm_num)]
    apply le_of_eq
    ring
  · intro hLS
    obtain ⟨δ, hδ, hb⟩ := hLS 1 one_pos
    set s₀ := min δ 1 / 2 with hs₀
    have hs₀0 : 0 < s₀ := by positivity
    have hs₀δ : s₀ < δ := by
      have := min_le_left δ 1; rw [hs₀]; linarith
    set y₀ : ℝ² := EuclideanSpace.single 0 s₀ with hy₀
    have hy₀n : ‖y₀‖ = s₀ := by simp [hy₀, hs₀0.le]
    set ψ₀ := expNegInvGlue (s₀ ^ 2) with hψ₀
    have hψ₀0 : 0 < ψ₀ := expNegInvGlue.pos_of_pos (by positivity)
    have hgrow : ∀ k : ℕ, (1 + ψ₀) ^ k * s₀ ≤ ‖(flatNS μ 1)^[k] y₀‖ := by
      intro k
      induction k with
      | zero => simp [hy₀n]
      | succ k ih =>
        rw [Function.iterate_succ_apply', norm_flatNS hμ (by norm_num)]
        set z := (flatNS μ 1)^[k] y₀
        have hz : s₀ ≤ ‖z‖ := le_trans (le_mul_of_one_le_left hs₀0.le
          (one_le_pow₀ (by linarith))) ih
        have hψ : ψ₀ ≤ expNegInvGlue (‖z‖ ^ 2) :=
          expNegInvGlue.monotone (pow_le_pow_left₀ hs₀0.le hz 2)
        calc (1 + ψ₀) ^ (k + 1) * s₀ = (1 + ψ₀) * ((1 + ψ₀) ^ k * s₀) := by ring
          _ ≤ (1 + ψ₀) * ‖z‖ := by gcongr
          _ ≤ (1 + 1 * expNegInvGlue (‖z‖ ^ 2)) * ‖z‖ := by
              gcongr; linarith
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / s₀) (by linarith : (1 : ℝ) < 1 + ψ₀)
    have h1 := hb y₀ (by rw [sub_zero, hy₀n]; exact hs₀δ) k
    rw [sub_zero] at h1
    have h2 := hgrow k
    rw [div_lt_iff₀ hs₀0] at hk
    linarith

end Verdict

end powerlib.Map.NeimarkSackerHigher
