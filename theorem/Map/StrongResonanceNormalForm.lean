import theorem.Map.StrongResonanceBoundary
import theorem.Map.NeimarkSackerFirstCoeff
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Strong resonance `1:4`: the reduction to the fifth-order normal form `nf14`

`theorem/Map/StrongResonanceBoundary.lean` decides the band `ℓ₁ < 0`, `|d| = |c₁|` of the strong
resonance `1:4` by `Λ = Re(c̄₁ (c₂ − e₁ c₁/d − e₀ c̄₁/d̄))`, for a map that is already conjugate
to the normal form `nf14` up to `O(‖x‖⁶)` (a hypothesis there). This module constructs that
conjugacy from the Taylor polynomial of degree five and gives the coefficients
`c₁, d, c₂, e₁, e₀` as functions of the Taylor coefficients.

* **The resonant normal form at every multiplier** (`homological_resonant`, `nfSeq`,
  `nfSeq_spec`): for any `μ` and a polynomial `Pf = μ z + O(|z|²)` in `z, z̄`, the change
  `U ↦ U − h ∘ U` removes at degree `d` every monomial `zʲ z̄ᵏ` with `μʲ μ̄ᵏ ≠ μ` (`h` solves the
  homological equation `h(μ z) − μ h(z) = R_d(z) − (resonant part)`, `homSolve`) and moves the
  resonant ones (`μʲ μ̄ᵏ = μ`, `resPart`) into the normal form `G`; after `n` steps
  `U(Pf(z)) − G(U(z)) = O(|z|^{n+2})` and every monomial of `G − μ z` is resonant of degree
  `2, …, n + 1`. No non-resonance is assumed: the construction is explicit (`nfStep`), so the
  coefficients of `G` are functions of the coefficients of `Pf`. Only the order of the remainder
  is used, as a function (`ev_homogeneousComponent_eq_zero_of_isBigO`: the components of degree
  `< e` of a polynomial that is `O(|z|ᵉ)` vanish).
* **At `μ = ±i`** (`μ⁴ = 1`, `μ² ≠ 1`) the resonant monomials of degree `≤ 5` are `z`, `z² z̄`,
  `z̄³`, `z³ z̄²`, `z z̄⁴`, `z⁵` (`resonant_mono_14`: `μʲ μ̄ᵏ = μ` iff `j − k ≡ 1 mod 4`), so the
  normal form after four steps is `nf14 μ c₁ d c₂ e₁ e₀` exactly (`ev_nfSeq_four`), with
  `c₁ = nf14Coeff μ Pf 2 1`, `d = nf14Coeff μ Pf 0 3`, `c₂ = nf14Coeff μ Pf 3 2`,
  `e₁ = nf14Coeff μ Pf 1 4`, `e₀ = nf14Coeff μ Pf 5 0` (the coefficients of the resonant monomials
  in `G`, computed by `nfSeq`).
* **The verdict from the Taylor polynomial** (`resonance14_nf14_of_jet`,
  `resonance14_boundary_of_jet`): a planar map with `cplx (F x) = Pf(cplx x) + O(‖x‖⁶)` is
  conjugate to `nf14` up to `O(‖x‖⁶)` by the polynomial change `U = ev (nfSeq μ Pf 4).1 ∘ cplx`
  (`U − cplx = O(‖x‖²)`, continuous), and `StrongResonanceBoundary.resonance14_boundary` applies:
  `ℓ₁ = Re(μ̄ c₁) < 0`, `|d| = |c₁|`, `Λ > 0` ⇒ locally asymptotically stable with
  `k^{−1/2} ≲ ‖Fᵏ y‖ ≲ k^{−1/4}`, and `‖Fᵏ y‖ ≳ k^{−1/4}` off every sector
  `λ · quartic (−c₁/d) (U y) > quartic (μ² c̄₁/d) (U y)` around the fast ray (read in `U`),
  `‖Fᵏ y‖ ≲ k^{−1/2}` for the orbits that stay in such a sector; `Λ < 0` ⇒ unstable.

Scope.
* Planar maps `F : ℝ² → ℝ²` with the expansion `cplx (F x) = Pf(cplx x) + O(‖x‖⁶)` as a hypothesis
  (`Pf` any polynomial in `z, z̄` with linear part `μ z`; its coefficients `Pf.coeff (mono j k)` are
  the Taylor coefficients `g_{jk}`). The coefficients are given by the recursion `nfSeq`, not by
  expanded closed formulas (those of `c₂, e₁, e₀` have dozens of terms in the `g_{jk}`); the
  cubic ones are the closed formulas of `Map.resonance14`: `c₁ = Map.nsCoeff μ g`,
  `d = Map.r14Coeff μ g` (`nf14Coeff_cubic`). Maps on `ℝⁿ` (the restriction to a centre manifold,
  with the candidate of order five): `theorem/Periodic/StrongResonanceBoundaryReduction.lean`.
* Generic; nothing here describes a physical system (foundation).

Source: Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*, §23 (the
homological equation, resonant monomials) and §35 (the resonance `1:4`); Kuznetsov, *Elements of
Applied Bifurcation Theory* (3rd ed.), §9.5.4; the open item of
`theorem/Map/StrongResonanceBoundary.lean` (Scope: "The near-identity change that brings a map with
the Taylor polynomial of degree five to `nf14` … is not constructed here"); the polynomial calculus
of `theorem/Map/NeimarkSackerHigher.lean` (`ev`, `comp`, `OrdGE`, `isBigO_ev_sub_pow`,
`ev_homogeneousComponent_eq_zero`).

Results.
* `rotFactor`, `homSolve`, `resPart`, `homological_resonant`, `coeff_resPart_ne_zero` — the
  homological equation at an arbitrary multiplier.
* `ordGE_sub_sum_homogeneousComponent`, `ev_homogeneousComponent_eq_zero_of_isBigO` — orders.
* `nfStep`, `nfSeq`, **`nfSeq_spec`** — the resonant normal form at every order.
* `resonant_mono_14`, `nf14Coeff`, **`ev_nfSeq_four`** — the normal form `nf14` at `μ = ±i`.
* **`nf14Coeff_cubic`** — `c₁ = Map.nsCoeff μ g`, `d = Map.r14Coeff μ g`.
* **`resonance14_nf14_of_jet`**, **`resonance14_boundary_of_jet`** — the conjugacy and the verdict
  from the Taylor polynomial of degree five.

Corrections.
None: an extension (the reduction assumed by `StrongResonanceBoundary.resonance14_boundary`).

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

open Filter Topology Asymptotics ComplexConjugate MvPolynomial

namespace powerlib.Map.StrongResonanceNormalForm

open Map.NeimarkSackerHigher
open Map.NeimarkSackerFirstCoeff (mono mono_zero mono_one eq_mono degree_mono)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ## The homological equation at an arbitrary multiplier -/

section Homological

/-- The factor `μʲ μ̄ᵏ` by which `z ↦ μ z` multiplies the monomial `zʲ z̄ᵏ` (`s = (j, k)`). -/
def rotFactor (μ : ℂ) (s : Fin 2 →₀ ℕ) : ℂ := μ ^ s 0 * conj μ ^ s 1

/-- The solution of the homological equation at degree `d`: the monomials of `R_d` with
`μʲ μ̄ᵏ ≠ μ`, divided by `μʲ μ̄ᵏ − μ`. -/
def homSolve (μ : ℂ) (d : ℕ) (R : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ s ∈ (homogeneousComponent d R).support, monomial s
    (if rotFactor μ s = μ then 0 else (homogeneousComponent d R).coeff s / (rotFactor μ s - μ))

/-- The resonant part of `R_d`: its monomials with `μʲ μ̄ᵏ = μ`. -/
def resPart (μ : ℂ) (d : ℕ) (R : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ s ∈ (homogeneousComponent d R).support, monomial s
    (if rotFactor μ s = μ then (homogeneousComponent d R).coeff s else 0)

@[tmio T, powerlib_foundation] theorem ordGE_homSolve (μ : ℂ) (d : ℕ)
    (R : MvPolynomial (Fin 2) ℂ) : OrdGE d (homSolve μ d R) :=
  ordGE_sum _ _ fun _ hs => ordGE_monomial _
    (degree_of_mem_support_homogeneousComponent hs).ge

@[tmio T, powerlib_foundation] theorem ordGE_resPart (μ : ℂ) (d : ℕ)
    (R : MvPolynomial (Fin 2) ℂ) : OrdGE d (resPart μ d R) :=
  ordGE_sum _ _ fun _ hs => ordGE_monomial _
    (degree_of_mem_support_homogeneousComponent hs).ge

/-- Every monomial of the resonant part is resonant and of degree `d`. -/
@[tmio T, powerlib_foundation] theorem coeff_resPart_ne_zero {μ : ℂ} {d : ℕ}
    {R : MvPolynomial (Fin 2) ℂ} {s : Fin 2 →₀ ℕ} (hs : (resPart μ d R).coeff s ≠ 0) :
    rotFactor μ s = μ ∧ s.degree = d := by
  classical
  rw [resPart, coeff_sum] at hs
  simp only [coeff_monomial] at hs
  rw [Finset.sum_ite_eq'] at hs
  split_ifs at hs with h1 h2
  · exact ⟨h2, degree_of_mem_support_homogeneousComponent h1⟩
  · exact absurd rfl hs
  · exact absurd rfl hs

/-- **The homological equation at an arbitrary multiplier.** Every polynomial `R_d` homogeneous of
degree `d` splits as `R_d(z) = h(μ z) − μ h(z) + r(z)`, `h = homSolve μ d R`, `r = resPart μ d R`
(its resonant monomials). -/
@[tmio T, powerlib_foundation] theorem homological_resonant (μ : ℂ) (d : ℕ)
    (R : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    ev (homogeneousComponent d R) z =
      ev (homSolve μ d R) (μ * z) - μ * ev (homSolve μ d R) z + ev (resPart μ d R) z := by
  classical
  set Rd := homogeneousComponent d R with hRd
  have hsplit : ∀ s ∈ Rd.support, Rd.coeff s * (z ^ s 0 * conj z ^ s 1) =
      ((if rotFactor μ s = μ then 0 else Rd.coeff s / (rotFactor μ s - μ)) *
        ((μ * z) ^ s 0 * conj (μ * z) ^ s 1) -
      μ * ((if rotFactor μ s = μ then 0 else Rd.coeff s / (rotFactor μ s - μ)) *
        (z ^ s 0 * conj z ^ s 1))) +
      (if rotFactor μ s = μ then Rd.coeff s else 0) * (z ^ s 0 * conj z ^ s 1) := by
    intro s _
    split_ifs with he
    · ring
    · have hn : rotFactor μ s - μ ≠ 0 := sub_ne_zero.mpr he
      rw [rotFactor] at hn
      rw [map_mul, mul_pow, mul_pow, rotFactor]
      field_simp
      ring
  rw [ev_eq_sum, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    homSolve, resPart, ev_sum, ev_sum, ev_sum, Finset.mul_sum]
  simp only [ev_monomial]
  rfl

end Homological

/-! ## Orders as functions -/

section Orders

/-- Removing the components of degree `< j` leaves a polynomial of order `j`. -/
@[tmio T, powerlib_foundation] theorem ordGE_sub_sum_homogeneousComponent
    (P : MvPolynomial (Fin 2) ℂ) (j : ℕ) :
    OrdGE j (P - ∑ i ∈ Finset.range j, homogeneousComponent i P) := by
  classical
  intro s hs
  rw [mem_support_iff, coeff_sub, coeff_sum] at hs
  simp only [coeff_homogeneousComponent] at hs
  rw [Finset.sum_ite_eq] at hs
  by_contra hlt
  have hlt' : s.degree ∈ Finset.range j := Finset.mem_range.mpr (not_le.mp hlt)
  simp [hlt'] at hs

/-- **The low components of a small polynomial vanish as functions.** If `P(z) = O(|z|ᵉ)`, then
`P_j(z) = 0` for every `j < e` and every `z` (real scaling, `ev_homogeneousComponent_eq_zero`,
applied to `P` minus its components of lower degree). -/
@[tmio T, powerlib_foundation] theorem ev_homogeneousComponent_eq_zero_of_isBigO
    {P : MvPolynomial (Fin 2) ℂ} {e : ℕ}
    (hO : (fun z => ev P z) =O[𝓝 0] fun z => ‖z‖ ^ e) :
    ∀ j < e, ∀ z, ev (homogeneousComponent j P) z = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj z
    set P' := P - ∑ i ∈ Finset.range j, homogeneousComponent i P with hP'
    have hP'o : OrdGE j P' := ordGE_sub_sum_homogeneousComponent P j
    have hev : ∀ w, ev P' w = ev P w := fun w => by
      rw [hP', ev_sub, ev_sum, Finset.sum_eq_zero fun i hi =>
        ih i (Finset.mem_range.mp hi) (by have := Finset.mem_range.mp hi; omega) w, sub_zero]
    have hO' : (fun w => ev P' w) =O[𝓝 0] fun w => ‖w‖ ^ (j + 1) := by
      simp_rw [hev]
      exact hO.trans (Dynamics.isBigO_pow_of_tendsto tendsto_norm_zero (by omega))
    have h := ev_homogeneousComponent_eq_zero hP'o hO' z
    have hc : homogeneousComponent j P' = homogeneousComponent j P := by
      rw [hP', map_sub, map_sum]
      rw [Finset.sum_eq_zero fun i hi => ?_, sub_zero]
      have hij : i ≠ j := by have := Finset.mem_range.mp hi; omega
      rw [homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous i P)]
      simp [hij.symm]
    rwa [hc] at h

end Orders

/-! ## The resonant normal form at every order -/

section NormalForm

/-- One step of the reduction at degree `d`: with `R = U ∘ Pf − G ∘ U`, the change becomes
`U − h ∘ U` (`h = homSolve μ d R`) and the normal form `G + resPart μ d R`. -/
def nfStep (μ : ℂ) (Pf : MvPolynomial (Fin 2) ℂ) (d : ℕ)
    (UG : MvPolynomial (Fin 2) ℂ × MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ × MvPolynomial (Fin 2) ℂ :=
  (UG.1 - comp (homSolve μ d (comp UG.1 Pf - comp UG.2 UG.1)) UG.1,
    UG.2 + resPart μ d (comp UG.1 Pf - comp UG.2 UG.1))

/-- The change and the normal form after `n` steps (degrees `2, …, n + 1`), starting from
`U = z`, `G = μ z`. -/
def nfSeq (μ : ℂ) (Pf : MvPolynomial (Fin 2) ℂ) :
    ℕ → MvPolynomial (Fin 2) ℂ × MvPolynomial (Fin 2) ℂ
  | 0 => (X 0, C μ * X 0)
  | n + 1 => nfStep μ Pf (n + 2) (nfSeq μ Pf n)

/-- **The resonant normal form at every order, for every multiplier.** For `Pf = μ z + O(|z|²)`
and `(U, G) = nfSeq μ Pf n`: `U − z` has order two, every monomial of `G − μ z` is resonant
(`μʲ μ̄ᵏ = μ`) of degree `2, …, n + 1`, and `U(Pf(z)) − G(U(z)) = O(|z|^{n+2})`. -/
@[tmio T, powerlib_foundation] theorem nfSeq_spec {μ : ℂ} {Pf : MvPolynomial (Fin 2) ℂ}
    (hPf : OrdGE 2 (Pf - C μ * X 0)) (n : ℕ) :
    OrdGE 2 ((nfSeq μ Pf n).1 - X 0) ∧
      (∀ s, ((nfSeq μ Pf n).2 - C μ * X 0).coeff s ≠ 0 →
        rotFactor μ s = μ ∧ 2 ≤ s.degree ∧ s.degree ≤ n + 1) ∧
      (fun z => ev (nfSeq μ Pf n).1 (ev Pf z) - ev (nfSeq μ Pf n).2 (ev (nfSeq μ Pf n).1 z))
        =O[𝓝 0] fun z => ‖z‖ ^ (n + 2) := by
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
  induction n with
  | zero =>
    refine ⟨show OrdGE 2 (X 0 - X 0) by simpa using ordGE_zero_poly 2,
      fun s hs => by simp [nfSeq] at hs, ?_⟩
    simp only [nfSeq, ev_X0, ev_mul, ev_C]
    exact hpf2
  | succ n ih =>
    obtain ⟨hU, hG, hR⟩ := ih
    set U := (nfSeq μ Pf n).1 with hUdef
    set G := (nfSeq μ Pf n).2 with hGdef
    set d := n + 2 with hd
    set R := comp U Pf - comp G U with hRdef
    set h := homSolve μ d R with hh
    set g := resPart μ d R with hg
    set Rd := homogeneousComponent d R with hRd
    have hseq : nfSeq μ Pf (n + 1) = (U - comp h U, G + g) := rfl
    rw [hseq]
    set U' := U - comp h U with hU'
    have hho : OrdGE d h := ordGE_homSolve μ d R
    have hgo : OrdGE d g := ordGE_resPart μ d R
    set Gr := G - C μ * X 0 with hGr
    have hGro : OrdGE 2 Gr := fun s hs => (hG s (mem_support_iff.mp hs)).2.1
    have hU1 : OrdGE 1 U := by
      have := (ordGE_X 0).add (hU.mono one_le_two)
      rwa [add_sub_cancel] at this
    have hU'o : OrdGE 2 (U' - X 0) := by
      rw [hU', sub_sub, add_comm, ← sub_sub]
      exact hU.sub (hho.comp hU1 |>.mono (by omega))
    refine ⟨hU'o, fun s hs => ?_, ?_⟩
    · rw [show G + g - C μ * X 0 = Gr + g by rw [hGr]; ring, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply] at hs
      by_cases h1 : Gr.coeff s = 0
      · rw [h1, zero_add] at hs
        obtain ⟨hr, hdeg⟩ := coeff_resPart_ne_zero hs
        exact ⟨hr, by omega, by omega⟩
      · obtain ⟨hr, h2, h3⟩ := hG s h1
        exact ⟨hr, h2, by omega⟩
    -- the identity of the step
    have hRev : ∀ z, ev R z = ev U (ev Pf z) - ev G (ev U z) := fun z => by
      rw [hRdef, ev_sub, ev_comp, ev_comp]
    have hU'a : ∀ w, ev U' w = ev U w - ev h (ev U w) := fun w => by rw [hU', ev_sub, ev_comp]
    have hGa : ∀ w, ev G w = ev Gr w + μ * w := fun w => by
      rw [hGr, ev_sub, ev_mul, ev_C, ev_X0]; ring
    have key : ∀ z, ev U' (ev Pf z) - ev (G + g) (ev U' z) =
        (ev R z - ev Rd z) - (ev h (ev U (ev Pf z)) - ev h (μ * z)) +
        μ * (ev h (ev U z) - ev h z) +
        (ev Gr (ev U z) - ev Gr (ev U z - ev h (ev U z))) - (ev g (ev U' z) - ev g z) := by
      intro z
      have e1 := hRev z
      have e2 := homological_resonant μ d R z
      rw [hGa] at e1
      rw [ev_add, hGa, hU'a, hU'a]
      linear_combination -e1 + e2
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
    have hhu : (fun z => ev h (ev U z)) =O[𝓝 0] fun z => ‖z‖ ^ d := isBigO_ev hho huO hu0
    have hhu0 : Tendsto (fun z => ev h (ev U z)) (𝓝 0) (𝓝 0) :=
      tendsto_ev (hho.mono (by omega)) hu0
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
    have b0 : (fun z => ev R z - ev Rd z) =O[𝓝 0] fun z => ‖z‖ ^ (d + 1) := by
      have hROev : (fun z => ev R z) =O[𝓝 0] fun z => ‖z‖ ^ d := by
        simp_rw [hRev]; exact hR
      have hlow := ev_homogeneousComponent_eq_zero_of_isBigO hROev
      have e : ∀ z, ev R z - ev Rd z =
          ev (R - ∑ i ∈ Finset.range (d + 1), homogeneousComponent i R) z := fun z => by
        rw [ev_sub R, ev_sum, Finset.sum_range_succ, Finset.sum_eq_zero fun i hi =>
          hlow i (Finset.mem_range.mp hi) z, zero_add]
      simp_rw [e]
      exact isBigO_ev (ordGE_sub_sum_homogeneousComponent R (d + 1)) hz hz0
    have b1 : (fun z => ev h (ev U (ev Pf z)) - ev h (μ * z)) =O[𝓝 0]
        fun z => ‖z‖ ^ (d + 1) := by
      have := isBigO_ev_sub_pow hho hpd hupfO hμz hupf0 hμz0 hupf2
      rwa [show d - 1 + 2 = d + 1 by omega] at this
    have b2 : (fun z => ev h (ev U z) - ev h z) =O[𝓝 0] fun z => ‖z‖ ^ (d + 1) := by
      have := isBigO_ev_sub_pow hho hpd huO hz hu0 hz0 hu2
      rwa [show d - 1 + 2 = d + 1 by omega] at this
    have b3 : (fun z => ev Gr (ev U z) - ev Gr (ev U z - ev h (ev U z))) =O[𝓝 0]
        fun z => ‖z‖ ^ (d + 1) := by
      have := isBigO_ev_sub_pow hGro one_le_two huO hu'O hu0 hu'0
        (hhu.congr_left fun z => by ring)
      rwa [show 2 - 1 + d = d + 1 by omega] at this
    have b4 : (fun z => ev g (ev U' z) - ev g z) =O[𝓝 0] fun z => ‖z‖ ^ (d + 1) := by
      have := isBigO_ev_sub_pow hgo hpd hu'O' hz hu'0' hz0 hu'2
      rwa [show d - 1 + 2 = d + 1 by omega] at this
    simp_rw [key]
    exact (((b0.sub b1).add (b2.const_mul_left μ)).add b3).sub b4

end NormalForm

/-! ## The normal form `nf14` at `μ = ±i` -/

section Res14

/-- **The resonant monomials at `1:4` up to degree five.** For `|μ| = 1`, `μ⁴ = 1`, `μ² ≠ 1`, a
monomial `zʲ z̄ᵏ` of degree `2 ≤ j + k ≤ 5` with `μʲ μ̄ᵏ = μ` (`j − k ≡ 1 mod 4`) is one of
`z² z̄`, `z̄³`, `z³ z̄²`, `z z̄⁴`, `z⁵`. -/
@[tmio T, powerlib_foundation] theorem resonant_mono_14 {μ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
    (h2 : μ ^ 2 ≠ 1) {s : Fin 2 →₀ ℕ} (hr : rotFactor μ s = μ) (hlo : 2 ≤ s.degree)
    (hhi : s.degree ≤ 5) :
    s = mono 2 1 ∨ s = mono 0 3 ∨ s = mono 3 2 ∨ s = mono 1 4 ∨ s = mono 5 0 := by
  have hμc : μ * conj μ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; norm_num
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hconj : conj μ = μ ^ 3 := by linear_combination (-conj μ) * h4 + μ ^ 3 * hμc
  have hpow : ∀ n : ℕ, μ ^ n = μ ^ (n % 4) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, h4, one_pow, one_mul]
  rw [rotFactor, hconj, ← pow_mul, ← pow_add, hpow] at hr
  have hmod : (s 0 + 3 * s 1) % 4 = 1 := by
    have hlt : (s 0 + 3 * s 1) % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases h : (s 0 + 3 * s 1) % 4
    · exfalso; apply h2; rw [pow_zero] at hr; rw [← hr]; norm_num
    · rfl
    · exfalso; apply h2
      have : μ * (μ - 1) = 0 := by linear_combination hr
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hμ0
      · rw [sub_eq_zero.mp h']; norm_num
    · exfalso; apply h2
      have : μ * (μ ^ 2 - 1) = 0 := by linear_combination hr
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hμ0
      · exact sub_eq_zero.mp h'
  rw [degree_fin_two] at hlo hhi
  rw [eq_mono s]
  obtain ⟨a, ha⟩ : ∃ a, s 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, s 1 = b := ⟨_, rfl⟩
  rw [ha, hb] at hmod hlo hhi ⊢
  have ha5 : a ≤ 5 := by omega
  have hb5 : b ≤ 5 := by omega
  interval_cases a <;> interval_cases b <;> simp_all

/-- **The coefficient of `zʲ z̄ᵏ` in the normal form after four steps** (degrees `2, …, 5`), a
function of the coefficients of `Pf`. At `μ = ±i`: `c₁ = nf14Coeff μ Pf 2 1`,
`d = nf14Coeff μ Pf 0 3`, `c₂ = nf14Coeff μ Pf 3 2`, `e₁ = nf14Coeff μ Pf 1 4`,
`e₀ = nf14Coeff μ Pf 5 0`. -/
def nf14Coeff (μ : ℂ) (Pf : MvPolynomial (Fin 2) ℂ) (j k : ℕ) : ℂ :=
  (nfSeq μ Pf 4).2.coeff (mono j k)

/-- **The normal form after four steps is `nf14`.** For `|μ| = 1`, `μ⁴ = 1`, `μ² ≠ 1` and
`Pf = μ z + O(|z|²)`, the normal form `G = (nfSeq μ Pf 4).2` is
`nf14 μ c₁ d c₂ e₁ e₀` with the coefficients `nf14Coeff`. -/
@[tmio T, powerlib_foundation] theorem ev_nfSeq_four {μ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
    (h2 : μ ^ 2 ≠ 1) {Pf : MvPolynomial (Fin 2) ℂ} (hPf : OrdGE 2 (Pf - C μ * X 0)) (w : ℂ) :
    ev (nfSeq μ Pf 4).2 w = StrongResonanceBoundary.nf14 μ (nf14Coeff μ Pf 2 1)
      (nf14Coeff μ Pf 0 3) (nf14Coeff μ Pf 3 2) (nf14Coeff μ Pf 1 4) (nf14Coeff μ Pf 5 0) w := by
  classical
  obtain ⟨-, hG, -⟩ := nfSeq_spec hPf 4
  set G := (nfSeq μ Pf 4).2 with hGdef
  set P := G - C μ * X 0 with hP
  have hcP : ∀ j k, 2 ≤ j + k → P.coeff (mono j k) = G.coeff (mono j k) := by
    intro j k hjk
    have hne : Finsupp.single (0 : Fin 2) 1 ≠ mono j k := by
      intro h
      have := congrArg Finsupp.degree h
      rw [degree_mono, Finsupp.degree_single] at this
      omega
    rw [hP, coeff_sub, C_mul_X_eq_monomial, coeff_monomial]
    simp [hne]
  set S : Finset (ℕ × ℕ) := {(2, 1), (0, 3), (3, 2), (1, 4), (5, 0)} with hS
  have hsub : P.support ⊆ S.image fun p => mono p.1 p.2 := by
    intro s hs
    obtain ⟨hr, hlo, hhi⟩ := hG s (mem_support_iff.mp hs)
    rw [Finset.mem_image]
    rcases resonant_mono_14 hμ h4 h2 hr hlo hhi with h | h | h | h | h
    · exact ⟨(2, 1), by simp [hS], h.symm⟩
    · exact ⟨(0, 3), by simp [hS], h.symm⟩
    · exact ⟨(3, 2), by simp [hS], h.symm⟩
    · exact ⟨(1, 4), by simp [hS], h.symm⟩
    · exact ⟨(5, 0), by simp [hS], h.symm⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => mono p.1 p.2) S := by
    intro p _ q _ hpq
    have h0 := congrArg (fun s : Fin 2 →₀ ℕ => s 0) hpq
    have h1 := congrArg (fun s : Fin 2 →₀ ℕ => s 1) hpq
    simp only [mono_zero, mono_one] at h0 h1
    exact Prod.ext h0 h1
  have hGa : ev G w = ev P w + μ * w := by rw [hP, ev_sub, ev_mul, ev_C, ev_X0]; ring
  rw [hGa, ev_eq_sum, Finset.sum_subset hsub fun s _ hs => by
    rw [notMem_support_iff.mp hs, zero_mul], Finset.sum_image hinj]
  simp only [hS, mono_zero, mono_one]
  norm_num
  rw [hcP 2 1 (by norm_num), hcP 0 3 (by norm_num), hcP 3 2 (by norm_num),
    hcP 1 4 (by norm_num), hcP 5 0 (by norm_num), StrongResonanceBoundary.nf14, nf14Coeff,
    nf14Coeff, nf14Coeff, nf14Coeff, nf14Coeff]
  ring

/-- **The cubic coefficients of `nf14` in the Taylor coefficients.** For `|μ| = 1`, `μ⁴ = 1`,
`μ² ≠ 1` and `Pf = μ z + O(|z|²)` with coefficients `gⱼₖ = Pf.coeff (mono j k)`:
`c₁ = nf14Coeff μ Pf 2 1 = Map.nsCoeff μ g` and `d = nf14Coeff μ Pf 0 3 = Map.r14Coeff μ g`, the
closed formulas of `Map.resonance14` (`NeimarkSackerFirstCoeff.cubic_normalForm_coeffs`: the
change `(nfSeq μ Pf 4).1` conjugates `Pf` to `w ↦ μ w + c₁ w² w̄ + d w̄³` up to `O(|z|⁴)`, the
fifth-order terms of `nf14` being `O(|z|⁵)`). -/
@[tmio T, powerlib_foundation] theorem nf14Coeff_cubic {μ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
    (h2 : μ ^ 2 ≠ 1) {Pf : MvPolynomial (Fin 2) ℂ} (hPf : OrdGE 2 (Pf - C μ * X 0)) :
    nf14Coeff μ Pf 2 1 = Map.nsCoeff μ (fun j k => Pf.coeff (mono j k)) ∧
      nf14Coeff μ Pf 0 3 = Map.r14Coeff μ (fun j k => Pf.coeff (mono j k)) := by
  obtain ⟨hU, -, hconjP⟩ := nfSeq_spec hPf 4
  set U := (nfSeq μ Pf 4).1 with hUdef
  have hU1 : OrdGE 1 U := by
    have := (ordGE_X 0).add (hU.mono one_le_two)
    rwa [add_sub_cancel] at this
  have hz : (fun z : ℂ => z) =O[𝓝 0] fun z => ‖z‖ := (isBigO_refl _ _).norm_right
  have hwO : (fun z => ev U z) =O[𝓝 0] fun z => ‖z‖ :=
    (isBigO_ev hU1 hz tendsto_id).congr_right fun z => pow_one _
  have q1 := Map.isBigO_monomial_conj hwO 3 2 (nf14Coeff μ Pf 3 2)
  have q2 := Map.isBigO_monomial_conj hwO 1 4 (nf14Coeff μ Pf 1 4)
  have q3 := Map.isBigO_monomial_conj hwO 5 0 (nf14Coeff μ Pf 5 0)
  have hq : (fun z => nf14Coeff μ Pf 3 2 * ev U z ^ 3 * conj (ev U z) ^ 2 +
      nf14Coeff μ Pf 1 4 * ev U z ^ 1 * conj (ev U z) ^ 4 +
      nf14Coeff μ Pf 5 0 * ev U z ^ 5 * conj (ev U z) ^ 0) =O[𝓝 0] fun z => ‖z‖ ^ 4 :=
    ((q1.add q2).add q3).trans (Dynamics.isBigO_pow_of_tendsto tendsto_norm_zero
      (by norm_num : 4 ≤ 5))
  have hμ1 : μ ≠ 1 := fun h => h2 (by rw [h, one_pow])
  have hμ3 : μ ^ 3 ≠ 1 := fun h => h2 (by
    have : μ = 1 := by linear_combination h4 - μ * h
    rw [this, one_pow])
  have hconj : (fun z => ev U (ev Pf z) - (μ * ev U z + nf14Coeff μ Pf 2 1 * ev U z ^ 2 *
      conj (ev U z) + nf14Coeff μ Pf 0 3 * conj (ev U z) ^ 3)) =O[𝓝 0] fun z => ‖z‖ ^ 4 :=
    by
    refine ((hconjP.trans (Dynamics.isBigO_pow_of_tendsto tendsto_norm_zero
      (by norm_num : 4 ≤ 4 + 2))).add hq).congr_left fun z => ?_
    rw [ev_nfSeq_four hμ h4 h2 hPf, StrongResonanceBoundary.nf14]
    ring
  have hc := NeimarkSackerFirstCoeff.cubic_normalForm_coeffs hμ hμ1 hμ3 hPf hU hconj
  exact ⟨hc.1, hc.2 h4⟩

end Res14

/-! ## The verdict from the Taylor polynomial -/

section Verdict

/-- **A planar map at `1:4` is conjugate to `nf14` up to `O(‖x‖⁶)`.** Let `F : ℝ² → ℝ²` have,
in the complex coordinate `cplx`, the expansion `cplx (F x) = Pf(cplx x) + O(‖x‖⁶)` with
`Pf = μ z + O(|z|²)` a polynomial in `z, z̄`, `|μ| = 1`, `μ⁴ = 1`, `μ² ≠ 1`. The polynomial change
`U = ev (nfSeq μ Pf 4).1 ∘ cplx` is continuous, `U − cplx = O(‖x‖²)`, `F = O(‖x‖)` and
`U(F x) − nf14 μ c₁ d c₂ e₁ e₀ (U x) = O(‖x‖⁶)` with the coefficients `nf14Coeff μ Pf` (the
hypotheses of `StrongResonanceBoundary.resonance14_boundary`). -/
@[tmio T, powerlib_foundation] theorem resonance14_nf14_of_jet {F : ℝ² → ℝ²} {μ : ℂ}
    (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1) (h2 : μ ^ 2 ≠ 1) {Pf : MvPolynomial (Fin 2) ℂ}
    (hPf : OrdGE 2 (Pf - C μ * X 0))
    (hF : (fun x : ℝ² => Map.cplx (F x) - ev Pf (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ 6) :
    (fun x => ev (nfSeq μ Pf 4).1 (Map.cplx x) - Map.cplx x) =O[𝓝 0] (fun x => ‖x‖ ^ 2) ∧
      (fun x => ev (nfSeq μ Pf 4).1 (Map.cplx (F x)) - StrongResonanceBoundary.nf14 μ
        (nf14Coeff μ Pf 2 1) (nf14Coeff μ Pf 0 3) (nf14Coeff μ Pf 3 2) (nf14Coeff μ Pf 1 4)
        (nf14Coeff μ Pf 5 0) (ev (nfSeq μ Pf 4).1 (Map.cplx x))) =O[𝓝 0] (fun x => ‖x‖ ^ 6) ∧
      F =O[𝓝 0] (fun x => ‖x‖) ∧ Continuous fun x => ev (nfSeq μ Pf 4).1 (Map.cplx x) := by
  obtain ⟨hU, -, hconjP⟩ := nfSeq_spec hPf 4
  set U := (nfSeq μ Pf 4).1 with hUdef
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
    (hF.trans ((Dynamics.isBigO_pow_of_tendsto tendsto_norm_zero (by omega : 1 ≤ 6)).congr_right
      fun x => pow_one _)).add hPc |>.congr_left fun x => sub_add_cancel _ _
  have hFO : F =O[𝓝 0] fun x => ‖x‖ :=
    (IsBigO.of_bound 1 (Eventually.of_forall fun x => by rw [← Map.norm_cplx, one_mul])).trans
      hFO'
  have hFc0 : Tendsto (fun x : ℝ² => Map.cplx (F x)) (𝓝 0) (𝓝 0) :=
    hFO'.trans_tendsto (tendsto_norm_zero (E := ℝ²))
  refine ⟨(isBigO_ev hU hc hc0).congr_left fun x => by simp, ?_, hFO, ?_⟩
  · have h1 := isBigO_ev_sub_pow hU1 le_rfl hFO' hPc hFc0 hPc0 hF
    rw [show 1 - 1 + 6 = 6 by norm_num] at h1
    have h3 : (fun x : ℝ² => ev U (ev Pf (Map.cplx x)) - ev (nfSeq μ Pf 4).2
        (ev U (Map.cplx x))) =O[𝓝 0] fun x => ‖x‖ ^ 6 :=
      (hconjP.comp_tendsto hc0).trans (IsBigO.of_bound 1 (Eventually.of_forall fun x => by
        simp [Map.norm_cplx]))
    refine (h1.add h3).congr_left fun x => ?_
    rw [ev_nfSeq_four hμ h4 h2 hPf]
    ring
  · have hv : Continuous fun x : ℝ² => (![Map.cplx x, conj (Map.cplx x)] : Fin 2 → ℂ) := by
      have hcx : Continuous fun x : ℝ² => Map.cplx x := by unfold Map.cplx; fun_prop
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact hcx
      · exact Complex.continuous_conj.comp hcx
    exact (MvPolynomial.continuous_eval U).comp hv

/-- **The verdict on the band `|d| = |c₁|`, `ℓ₁ < 0` from the Taylor polynomial of degree five.**
For a planar map with `cplx (F x) = Pf(cplx x) + O(‖x‖⁶)`, `Pf = μ z + O(|z|²)`, `μ = ±i`
(`|μ| = 1`, `μ⁴ = 1`, `μ² ≠ 1`), and the normal-form coefficients
`c₁ = nf14Coeff μ Pf 2 1`, `d = nf14Coeff μ Pf 0 3`, `c₂ = nf14Coeff μ Pf 3 2`,
`e₁ = nf14Coeff μ Pf 1 4`, `e₀ = nf14Coeff μ Pf 5 0`: if `ℓ₁ = Re(μ̄ c₁) < 0` and `|d| = |c₁|`, then
`Λ = Re(c̄₁ (c₂ − e₁ c₁/d − e₀ c̄₁/d̄)) > 0` ⇒ `0` is locally asymptotically stable, with the upper
rate `‖Fᵏ y‖⁴ (1 + A k ‖y‖⁴) ≤ B ‖y‖⁴` and the lower rate `‖y‖² ≤ B ‖Fᵏ y‖² (1 + B k ‖y‖²)`
for `‖y‖ < δ` (`k^{−1/2} ≲ ‖Fᵏ y‖ ≲ k^{−1/4}`), and, for every `λ > 0`, the lower rate
`‖y‖⁴ ≤ B ‖Fᵏ y‖⁴ (1 + B k ‖y‖⁴)` (`‖Fᵏ y‖ ≳ k^{−1/4}`) for the `y` off the sector around the fast
ray read in the constructed coordinate `U = ev (nfSeq μ Pf 4).1 ∘ cplx`:
`λ · quartic (−c₁/d) (U y) ≤ quartic (μ² c̄₁/d) (U y)`, while the orbits that stay in the closed
sector (`quartic (μ² c̄₁/d) (U (Fʲ y)) ≤ λ · quartic (−c₁/d) (U (Fʲ y))` for every `j`) satisfy
`‖Fᵏ y‖² (1 + A k ‖y‖²) ≤ B ‖y‖²` (`‖Fᵏ y‖ = O(k^{−1/2})`), and, if `F` is continuous, such
orbits exist (for every `λ > 0`) from a start on every segment `cplx y = r ζ (1 + iτ)`,
`|τ| ≤ 1`, across each fast half-ray `ℝ₊ ζ` (`(μ² c̄₁/d) ζ⁴ = 1`) at every small distance `r`;
`Λ < 0` ⇒ `0` is unstable (`StrongResonanceBoundary.resonance14_boundary` through
`resonance14_nf14_of_jet`). -/
@[tmio T, powerlib_foundation] theorem resonance14_boundary_of_jet {F : ℝ² → ℝ²} {μ : ℂ}
    (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1) (h2 : μ ^ 2 ≠ 1) {Pf : MvPolynomial (Fin 2) ℂ}
    (hPf : OrdGE 2 (Pf - C μ * X 0))
    (hF : (fun x : ℝ² => Map.cplx (F x) - ev Pf (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ ^ 6)
    (hl : (conj μ * nf14Coeff μ Pf 2 1).re < 0)
    (hdc : ‖nf14Coeff μ Pf 0 3‖ = ‖nf14Coeff μ Pf 2 1‖) :
    (0 < StrongResonanceBoundary.r14BoundaryCoeff (nf14Coeff μ Pf 2 1) (nf14Coeff μ Pf 0 3)
        (nf14Coeff μ Pf 3 2) (nf14Coeff μ Pf 1 4) (nf14Coeff μ Pf 5 0) →
        Map.LocalAsymptoticStable F 0 ∧
          (∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ y : ℝ², ‖y‖ < δ → ∀ k : ℕ,
            ‖F^[k] y‖ ^ 4 * (1 + A * k * ‖y‖ ^ 4) ≤ B * ‖y‖ ^ 4 ∧
              ‖y‖ ^ 2 ≤ B * ‖F^[k] y‖ ^ 2 * (1 + B * k * ‖y‖ ^ 2)) ∧
          (∀ lam > 0, ∃ δ > 0, ∃ B > 0, ∀ y : ℝ², ‖y‖ < δ →
            lam * StrongResonanceBoundary.quartic (-nf14Coeff μ Pf 2 1 / nf14Coeff μ Pf 0 3)
                (ev (nfSeq μ Pf 4).1 (Map.cplx y)) ≤
              StrongResonanceBoundary.quartic
                (μ ^ 2 * conj (nf14Coeff μ Pf 2 1) / nf14Coeff μ Pf 0 3)
                (ev (nfSeq μ Pf 4).1 (Map.cplx y)) → ∀ k : ℕ,
              ‖y‖ ^ 4 ≤ B * ‖F^[k] y‖ ^ 4 * (1 + B * k * ‖y‖ ^ 4)) ∧
          (∀ lam > 0, ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ y : ℝ², ‖y‖ < δ →
            (∀ j : ℕ, StrongResonanceBoundary.quartic
                (μ ^ 2 * conj (nf14Coeff μ Pf 2 1) / nf14Coeff μ Pf 0 3)
                (ev (nfSeq μ Pf 4).1 (Map.cplx (F^[j] y))) ≤
              lam * StrongResonanceBoundary.quartic
                (-nf14Coeff μ Pf 2 1 / nf14Coeff μ Pf 0 3)
                (ev (nfSeq μ Pf 4).1 (Map.cplx (F^[j] y)))) → ∀ k : ℕ,
              ‖F^[k] y‖ ^ 2 * (1 + A * k * ‖y‖ ^ 2) ≤ B * ‖y‖ ^ 2) ∧
          (Continuous F → ∀ lam > 0, ∃ r₁ > 0, ∀ ζ : ℂ,
            μ ^ 2 * conj (nf14Coeff μ Pf 2 1) / nf14Coeff μ Pf 0 3 * ζ ^ 4 = 1 →
            ∀ r : ℝ, 0 < r → r < r₁ → ∃ τ ∈ Set.Icc (-1 : ℝ) 1, ∀ j : ℕ,
            StrongResonanceBoundary.quartic
                (μ ^ 2 * conj (nf14Coeff μ Pf 2 1) / nf14Coeff μ Pf 0 3)
                (ev (nfSeq μ Pf 4).1 (Map.cplx
                  (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)))))) ≤
              lam * StrongResonanceBoundary.quartic
                (-nf14Coeff μ Pf 2 1 / nf14Coeff μ Pf 0 3)
                (ev (nfSeq μ Pf 4).1 (Map.cplx
                  (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)))))))) ∧
      (StrongResonanceBoundary.r14BoundaryCoeff (nf14Coeff μ Pf 2 1) (nf14Coeff μ Pf 0 3)
        (nf14Coeff μ Pf 3 2) (nf14Coeff μ Pf 1 4) (nf14Coeff μ Pf 5 0) < 0 →
        Map.Unstable F 0) := by
  obtain ⟨hUx, hD, hFx, hUc⟩ := resonance14_nf14_of_jet hμ h4 h2 hPf hF
  obtain ⟨hs, hu⟩ := StrongResonanceBoundary.resonance14_boundary hμ h4 hUx hD hFx hl hdc
  refine ⟨fun h => ?_, fun h => hu h hUc⟩
  obtain ⟨h1, h2, h3, h4', h5⟩ := hs h
  exact ⟨h1, h2, h3, h4', fun hFc => h5 hFc hUc⟩

end Verdict

end powerlib.Map.StrongResonanceNormalForm
