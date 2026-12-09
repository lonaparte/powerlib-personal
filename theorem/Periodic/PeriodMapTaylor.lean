import theorem.Periodic.FlowDerivative
import theorem.Periodic.ForcedRegime
import Mathlib.Analysis.Calculus.TaylorIntegral

/-! # The second and third variations of the flow

Along a solution `x_*` of `ẋ = G(t, x)` let the field have the Taylor expansion
`G(r, x_* + u) = G(r, x_*) + A(r) u + Q₂(r)(u, u) + Q₃(r)(u, u, u) + O(‖u‖⁴)`. Then the solution
from `x_*(s) + e` is `x(t) = x_*(t) + y₁(t) + y₂(t) + y₃(t) + O(‖e‖⁴)`, where `y₁, y₂, y₃` solve the
first, second and third variational equations

* `ẏ₁ = A y₁`, `y₁(s) = e` (`y₁(t) = Φ(t, s) e`),
* `ẏ₂ = A y₂ + Q₂(y₁, y₁)`, `y₂(s) = 0`,
* `ẏ₃ = A y₃ + Q₂(y₁, y₂) + Q₂(y₂, y₁) + Q₃(y₁, y₁, y₁)`, `y₃(s) = 0`;

for `Q₂ = D_x²G/2`, `Q₃ = D_x³G/6` (symmetric) these are `ẏ₂ = A y₂ + ½ D²G[y₁, y₁]` and
`ẏ₃ = A y₃ + D²G[y₁, y₂] + ⅙ D³G[y₁, y₁, y₁]`. By variation of constants `y₂(t) = P₂(t)(e, e)`
and `y₃(t) = P₃(t)(e, e, e)` with the bilinear and trilinear maps
`P₂(t)(e, f) = ∫ₛᵗ Φ(t, r) Q₂(r)(Φ(r, s) e, Φ(r, s) f) dr` and
`P₃(t)(m) = ∫ₛᵗ Φ(t, r) [Q₂(r)(Φ(r, s) m₀, P₂(r)(m₁, m₂)) + Q₂(r)(P₂(r)(m₀, m₁), Φ(r, s) m₂) +
Q₃(r)(Φ(r, s) m₀, Φ(r, s) m₁, Φ(r, s) m₂)] dr`. This file defines `P₂`, `P₃` and proves that they
solve these equations. At `s = 0`, `t = T` and a `T`-periodic `x_*` they are the coefficients of
the expansion `P(p + e) = p + M e + P₂(e, e) + P₃(e, e, e) + O(‖e‖⁴)` of the period map that
`theorem/Periodic/FlipReduction.lean` takes as its hypothesis `hTay`, with `M = Φ(T, 0)`; the
expansion itself is the case `N = 3` of the expansion to every order,
`PeriodMapJet.periodMap_taylor` (from `PeriodMapJet.periodMap_jet`, whose coefficients of orders
two and three are `P₂`, `P₃`: `PeriodMapJet.bilin_flowJet_two`, `PeriodMapJet.flowJet_three`).

Scope.
* `ℝ^X` (`X → ℝ`, finite `X`, sup norm), continuous time, as in
  `theorem/Periodic/FlowDerivative.lean`; continuous coefficient fields `A` (matrices), `Q₂`
  (continuous bilinear maps) and `Q₃` (continuous trilinear maps, `ContinuousMultilinearMap` on
  `Fin 3`); `Q₂`, `Q₃` need not be symmetric.
* `P₂ = secondVariation` and `P₃ = thirdVariation` are defined by their values on (pairs, triples
  of) basis vectors (`bilinOfBasis`, `multilinOfBasis`); `secondVariation_apply`,
  `thirdVariation_apply` identify them with the solutions of the forced variational equations
  for all arguments, through the linearity of the forced response in its input (`resp_add`,
  `resp_smul`, by uniqueness of solutions).
* Taylor's theorem to every order `N` with an explicit remainder (`norm_taylor_le`, Mathlib
  `map_add_eq_sum_add_integral_iteratedFDeriv`); the Taylor coefficients of a field along a curve
  are `PeriodMapJet.taylorSeries` (orders two and three: `PeriodMapJet.taylor2`,
  `PeriodMapJet.taylor3`, `PeriodMapJet.taylor_along_of_contDiff`).
* Generic mathematics; no model family.

Source: Hartman, *Ordinary Differential Equations*, Ch. V (higher differentiability with respect
to initial conditions; the higher variational equations); Kuznetsov, *Elements of Applied
Bifurcation Theory* (3rd ed.), §5.4 (the Taylor coefficients of a Poincaré map, entering the
normal-form coefficients); the open item of `theorem/Periodic/FlipReduction.lean` (Scope: the
cubic Taylor expansion of the period map was a hypothesis there).

Results.
* `resp`, `resp_eq_integral`, `resp_start`, `hasDerivAt_resp`, `resp_add`, `resp_smul`,
  `norm_resp_le` — the response `y(t) = ∫ₛᵗ Φ(t, r) u(r) dr` of `ẏ = A y + u`, `y(s) = 0`.
* `bilinOfBasis`, `bilinOfBasis_apply`, `bilinOfBasis_eq`, `multilinOfBasis`,
  `multilinOfBasis_apply`, `multilinOfBasis_eq` — (multi)linear maps on `ℝ^X` from their values
  on basis vectors.
* `continuous_transition_mulVec`, `secondSource`, `continuous_secondSource`, `secondVariation`,
  `secondVariation_apply`, `hasDerivAt_secondVariation`, `secondVariation_eq_integral` — the
  second variation `P₂(t)`.
* `thirdSource`, `continuous_thirdSource`, `thirdSource_update_add`, `thirdSource_update_smul`,
  `thirdVariation`, `thirdVariation_apply`, `hasDerivAt_thirdVariation`,
  `thirdVariation_eq_integral` — the third variation `P₃(t)`.
* `norm_taylor_le` — Taylor's theorem to every order `N` with the remainder
  `B/(N + 1)! ‖u‖^{N+1}` (used by `theorem/Periodic/PeriodMapJet.lean`).

Corrections.
None: an extension (the coefficients of the cubic Taylor expansion of the period map, a
hypothesis of `theorem/Periodic/FlipReduction.lean`, as solutions of the variational equations).

Family and connection conclusions.
None: static evidence on nonautonomous ODEs (the Taylor expansion of the flow).
-/

noncomputable section
namespace powerlib.Periodic.PeriodMapTaylor

open Set Matrix Function Filter Topology
open scoped Matrix.Norms.Operator
open FlowDerivative (norm_le_of_hasDerivWithinAt)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## The response of the forced variational equation -/

/-- The response of `ẏ = A(t) y + u(t)` with `y(s) = 0`: LeanForControl's forced response with
input matrix `I`, `y(t) = ∫ₛᵗ Φ(t, r) u(r) dr` (`resp_eq_integral`). -/
def resp (A : ℝ → Matrix X X ℝ) (u : ℝ → X → ℝ) (s : ℝ) : ℝ → X → ℝ :=
  LinearSystems.forcedResponse A (fun _ => (1 : Matrix X X ℝ)) u s 0

variable {A : ℝ → Matrix X X ℝ}

@[tmio T, powerlib_foundation] theorem resp_eq_integral (u : ℝ → X → ℝ) (s t : ℝ) :
    resp A u s t = ∫ r in s..t, transition A t r *ᵥ u r := by
  simp [resp, LinearSystems.forcedResponse]

@[tmio T, powerlib_foundation] theorem resp_start (u : ℝ → X → ℝ) (s : ℝ) : resp A u s s = 0 :=
  LinearSystems.variationOfConstants_self s 0

@[tmio T, powerlib_foundation] theorem hasDerivAt_resp (hA : Continuous A) {u : ℝ → X → ℝ}
    (hu : Continuous u) (s r : ℝ) :
    HasDerivAt (resp A u s) (A r *ᵥ resp A u s r + u r) r :=
  hasDerivAt_forcedResponse hA hu s 0 r

@[tmio T, powerlib_foundation] theorem resp_add (hA : Continuous A) {u₁ u₂ : ℝ → X → ℝ}
    (hu₁ : Continuous u₁) (hu₂ : Continuous u₂) (s : ℝ) :
    resp A (fun r => u₁ r + u₂ r) s = fun r => resp A u₁ s r + resp A u₂ s r := by
  refine forced_eq_of_eq hA (hu₁.add hu₂) (hasDerivAt_resp hA (hu₁.add hu₂) s)
    (fun r => ?_) (t₀ := s) (by simp [resp_start])
  convert (hasDerivAt_resp hA hu₁ s r).add (hasDerivAt_resp hA hu₂ s r) using 1
  rw [Matrix.mulVec_add, Pi.add_apply]
  abel

@[tmio T, powerlib_foundation] theorem resp_smul (hA : Continuous A) {u : ℝ → X → ℝ}
    (hu : Continuous u) (c : ℝ) (s : ℝ) :
    resp A (fun r => c • u r) s = fun r => c • resp A u s r := by
  have hcu : Continuous fun r => c • u r := hu.const_smul c
  have h1 : ∀ r, HasDerivAt (resp A (fun r => c • u r) s)
      (A r *ᵥ resp A (fun r => c • u r) s r + c • u r) r := hasDerivAt_resp hA hcu s
  have h2 : ∀ r, HasDerivAt (fun r => c • resp A u s r)
      (A r *ᵥ (c • resp A u s r) + c • u r) r := fun r => by
    have := (hasDerivAt_resp hA hu s r).const_smul c
    rwa [smul_add, ← Matrix.mulVec_smul] at this
  exact forced_eq_of_eq (f := fun r => c • u r) hA hcu h1 h2 (t₀ := s)
    (by simp [resp_start])

/-- Grönwall for the response: `‖A(r) v‖ ≤ K ‖v‖` and `‖u‖ ≤ ε` on `[s, t]` give
`‖y(r)‖ ≤ ε (t − s) e^{K(t − s)}` on `[s, t]`. -/
@[tmio T, powerlib_foundation] theorem norm_resp_le (hA : Continuous A) {u : ℝ → X → ℝ}
    (hu : Continuous u) {s t K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hAK : ∀ r ∈ Icc s t, ∀ v, ‖A r *ᵥ v‖ ≤ K * ‖v‖) (hub : ∀ r ∈ Icc s t, ‖u r‖ ≤ ε) :
    ∀ r ∈ Icc s t, ‖resp A u s r‖ ≤ ε * (t - s) * Real.exp (K * (t - s)) := by
  intro r hr
  have h := norm_le_of_hasDerivWithinAt hK hε
    (fun q _ => (hasDerivAt_resp hA hu s q).hasDerivWithinAt)
    (fun q hq => (norm_add_le _ _).trans (add_le_add (hAK q (Ico_subset_Icc_self hq) _)
      (hub q (Ico_subset_Icc_self hq))))
    (by rw [resp_start, norm_zero]) r hr
  simpa using h

/-! ## Multilinear maps on `ℝ^X` from their values on basis vectors -/

/-- The bilinear map on `ℝ^X` with the values `c i j` on pairs of standard basis vectors. -/
def bilinOfBasis (c : X → X → X → ℝ) : (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] X → ℝ :=
  ∑ i, ∑ j, (ContinuousLinearMap.proj i : (X → ℝ) →L[ℝ] ℝ).smulRight
    ((ContinuousLinearMap.proj j : (X → ℝ) →L[ℝ] ℝ).smulRight (c i j))

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem bilinOfBasis_apply (c : X → X → X → ℝ) (e f : X → ℝ) :
    bilinOfBasis c e f = ∑ i, ∑ j, (e i * f j) • c i j := by
  simp [bilinOfBasis, _root_.sum_apply, smul_smul]

/-- A bilinear map is the interpolation of its values on pairs of basis vectors. -/
@[tmio T, powerlib_foundation] theorem bilinOfBasis_eq (B : (X → ℝ) →ₗ[ℝ] (X → ℝ) →ₗ[ℝ] X → ℝ)
    (e f : X → ℝ) :
    bilinOfBasis (fun i j => B (Pi.single i 1) (Pi.single j 1)) e f = B e f := by
  have hsum : ∀ g : X → ℝ, g = ∑ i, g i • (Pi.single i 1 : X → ℝ) := fun g => by
    conv_lhs => rw [← Finset.univ_sum_single g]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [bilinOfBasis_apply]
  conv_rhs => rw [hsum e, hsum f]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

/-- The multilinear map on `(ℝ^X)^ι` with the values `c f` on tuples of standard basis vectors
`(e_{f l})_l`. -/
def multilinOfBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (c : (ι → X) → X → ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : ι => X → ℝ) (X → ℝ) :=
  ∑ f : ι → X, (ContinuousMultilinearMap.mkPiRing ℝ ι (c f)).compContinuousLinearMap
    fun l => (ContinuousLinearMap.proj (f l) : (X → ℝ) →L[ℝ] ℝ)

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem multilinOfBasis_apply {ι : Type*} [Fintype ι]
    [DecidableEq ι] (c : (ι → X) → X → ℝ) (m : ι → X → ℝ) :
    multilinOfBasis c m = ∑ f : ι → X, (∏ l, m l (f l)) • c f := by
  simp [multilinOfBasis, _root_.sum_apply]

/-- A multilinear map is the interpolation of its values on tuples of basis vectors. -/
@[tmio T, powerlib_foundation] theorem multilinOfBasis_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : MultilinearMap ℝ (fun _ : ι => X → ℝ) (X → ℝ)) (m : ι → X → ℝ) :
    multilinOfBasis (fun f => M fun l => Pi.single (f l) 1) m = M m := by
  rw [multilinOfBasis_apply]
  have hm : m = fun l => ∑ j, m l j • (Pi.single j 1 : X → ℝ) := by
    funext l
    conv_lhs => rw [← Finset.univ_sum_single (m l)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  conv_rhs => rw [hm, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [MultilinearMap.map_smul_univ]

/-! ## The second and third variations -/

variable {Q₂ : ℝ → (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] X → ℝ}
  {Q₃ : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => X → ℝ) (X → ℝ)}

@[tmio T, powerlib_foundation] theorem continuous_transition_mulVec (hA : Continuous A) (s : ℝ)
    (v : X → ℝ) : Continuous fun r => transition A r s *ᵥ v :=
  continuous_iff_continuousAt.2 fun r =>
    (FlowDerivative.hasDerivAt_transition_mulVec hA s v r).continuousAt

/-- The source of the second variational equation, `Q₂(r)(Φ(r, s) e, Φ(r, s) f)`. -/
def secondSource (A : ℝ → Matrix X X ℝ) (Q₂ : ℝ → (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] X → ℝ) (s : ℝ)
    (e f : X → ℝ) (r : ℝ) : X → ℝ :=
  Q₂ r (transition A r s *ᵥ e) (transition A r s *ᵥ f)

@[tmio T, powerlib_foundation] theorem continuous_secondSource (hA : Continuous A)
    (hQ₂ : Continuous Q₂) (s : ℝ) (e f : X → ℝ) : Continuous (secondSource A Q₂ s e f) :=
  (hQ₂.clm_apply (continuous_transition_mulVec hA s e)).clm_apply
    (continuous_transition_mulVec hA s f)

/-- The second variation `P₂(t)`: the bilinear map whose value at `(e, f)` is the value at `t` of
the solution of `ẏ = A(r) y + Q₂(r)(Φ(r, s) e, Φ(r, s) f)`, `y(s) = 0`
(`secondVariation_apply`), i.e. `P₂(t)(e, f) = ∫ₛᵗ Φ(t, r) Q₂(r)(Φ(r, s) e, Φ(r, s) f) dr`. It is
defined by its values on pairs of basis vectors. -/
def secondVariation (A : ℝ → Matrix X X ℝ) (Q₂ : ℝ → (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] X → ℝ)
    (s t : ℝ) : (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] X → ℝ :=
  bilinOfBasis fun i j => resp A (secondSource A Q₂ s (Pi.single i 1) (Pi.single j 1)) s t

@[tmio T, powerlib_foundation] theorem secondVariation_apply (hA : Continuous A)
    (hQ₂ : Continuous Q₂) (s t : ℝ) (e f : X → ℝ) :
    secondVariation A Q₂ s t e f = resp A (secondSource A Q₂ s e f) s t := by
  have hc := continuous_secondSource hA hQ₂ s
  let B : (X → ℝ) →ₗ[ℝ] (X → ℝ) →ₗ[ℝ] X → ℝ :=
    LinearMap.mk₂ ℝ (fun e f => resp A (secondSource A Q₂ s e f) s t)
      (fun e₁ e₂ f => by
        have h : secondSource A Q₂ s (e₁ + e₂) f =
            fun r => secondSource A Q₂ s e₁ f r + secondSource A Q₂ s e₂ f r := by
          funext r; simp [secondSource, Matrix.mulVec_add]
        simp only [h, resp_add hA (hc e₁ f) (hc e₂ f)])
      (fun c e f => by
        have h : secondSource A Q₂ s (c • e) f = fun r => c • secondSource A Q₂ s e f r := by
          funext r; simp [secondSource, Matrix.mulVec_smul]
        simp only [h, resp_smul hA (hc e f)])
      (fun e f₁ f₂ => by
        have h : secondSource A Q₂ s e (f₁ + f₂) =
            fun r => secondSource A Q₂ s e f₁ r + secondSource A Q₂ s e f₂ r := by
          funext r; simp [secondSource, Matrix.mulVec_add]
        simp only [h, resp_add hA (hc e f₁) (hc e f₂)])
      (fun c e f => by
        have h : secondSource A Q₂ s e (c • f) = fun r => c • secondSource A Q₂ s e f r := by
          funext r; simp [secondSource, Matrix.mulVec_smul]
        simp only [h, resp_smul hA (hc e f)])
  exact bilinOfBasis_eq B e f

@[tmio T, powerlib_foundation] theorem hasDerivAt_secondVariation (hA : Continuous A)
    (hQ₂ : Continuous Q₂) (s : ℝ) (e f : X → ℝ) (r : ℝ) :
    HasDerivAt (fun r => secondVariation A Q₂ s r e f)
      (A r *ᵥ secondVariation A Q₂ s r e f + secondSource A Q₂ s e f r) r := by
  have h : (fun r => secondVariation A Q₂ s r e f) = resp A (secondSource A Q₂ s e f) s :=
    funext fun r => secondVariation_apply hA hQ₂ s r e f
  rw [h, secondVariation_apply hA hQ₂ s r e f]
  exact hasDerivAt_resp hA (continuous_secondSource hA hQ₂ s e f) s r

/-- The source of the third variational equation:
`Q₂(r)(Φ(r, s) m₀, P₂(r)(m₁, m₂)) + Q₂(r)(P₂(r)(m₀, m₁), Φ(r, s) m₂) + Q₃(r)(Φ(r, s) m)`,
trilinear in `m`; on the diagonal `m = (e, e, e)` it is
`Q₂(y₁, y₂) + Q₂(y₂, y₁) + Q₃(y₁, y₁, y₁)` with `y₁ = Φ(r, s) e`, `y₂ = P₂(r)(e, e)`. -/
def thirdSource (A : ℝ → Matrix X X ℝ) (Q₂ : ℝ → (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] X → ℝ)
    (Q₃ : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => X → ℝ) (X → ℝ)) (s : ℝ)
    (m : Fin 3 → X → ℝ) (r : ℝ) : X → ℝ :=
  Q₂ r (transition A r s *ᵥ m 0) (secondVariation A Q₂ s r (m 1) (m 2)) +
    Q₂ r (secondVariation A Q₂ s r (m 0) (m 1)) (transition A r s *ᵥ m 2) +
    Q₃ r (fun l => transition A r s *ᵥ m l)

@[tmio T, powerlib_foundation] theorem continuous_thirdSource (hA : Continuous A)
    (hQ₂ : Continuous Q₂) (hQ₃ : Continuous Q₃) (s : ℝ) (m : Fin 3 → X → ℝ) :
    Continuous (thirdSource A Q₂ Q₃ s m) := by
  have hΦ := continuous_transition_mulVec hA s
  have hP : ∀ a b : X → ℝ, Continuous fun r => secondVariation A Q₂ s r a b := fun a b =>
    continuous_iff_continuousAt.2 fun r =>
      (hasDerivAt_secondVariation hA hQ₂ s a b r).continuousAt
  have h3 : Continuous fun r => Q₃ r (fun l => transition A r s *ᵥ m l) :=
    continuous_eval.comp (hQ₃.prodMk (continuous_pi fun l => hΦ (m l)))
  exact (((hQ₂.clm_apply (hΦ (m 0))).clm_apply (hP _ _)).add
    ((hQ₂.clm_apply (hP _ _)).clm_apply (hΦ (m 2)))).add h3

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem mulVec_update (M : Matrix X X ℝ)
    (m : Fin 3 → X → ℝ) (i : Fin 3) (z : X → ℝ) :
    (fun l => M *ᵥ update m i z l) = update (fun l => M *ᵥ m l) i (M *ᵥ z) := by
  funext l
  by_cases h : l = i
  · subst h; simp
  · simp [Function.update_of_ne h]

@[tmio T, powerlib_foundation] theorem thirdSource_update_add (s : ℝ) (m : Fin 3 → X → ℝ)
    (i : Fin 3) (x y : X → ℝ) (r : ℝ) :
    thirdSource A Q₂ Q₃ s (update m i (x + y)) r =
      thirdSource A Q₂ Q₃ s (update m i x) r + thirdSource A Q₂ Q₃ s (update m i y) r := by
  have h3 : Q₃ r (fun l => transition A r s *ᵥ update m i (x + y) l) =
      Q₃ r (fun l => transition A r s *ᵥ update m i x l) +
        Q₃ r (fun l => transition A r s *ᵥ update m i y l) := by
    rw [mulVec_update, mulVec_update, mulVec_update, Matrix.mulVec_add,
      (Q₃ r).map_update_add]
  simp only [thirdSource]
  rw [h3]
  fin_cases i <;> simp [Matrix.mulVec_add] <;> abel

@[tmio T, powerlib_foundation] theorem thirdSource_update_smul (s : ℝ) (m : Fin 3 → X → ℝ)
    (i : Fin 3) (c : ℝ) (x : X → ℝ) (r : ℝ) :
    thirdSource A Q₂ Q₃ s (update m i (c • x)) r = c • thirdSource A Q₂ Q₃ s (update m i x) r := by
  have h3 : Q₃ r (fun l => transition A r s *ᵥ update m i (c • x) l) =
      c • Q₃ r (fun l => transition A r s *ᵥ update m i x l) := by
    rw [mulVec_update, mulVec_update, Matrix.mulVec_smul, (Q₃ r).map_update_smul]
  simp only [thirdSource]
  rw [h3]
  fin_cases i <;> simp [Matrix.mulVec_smul, smul_add]

/-- The third variation `P₃(t)`: the trilinear map whose value at `m` is the value at `t` of the
solution of `ẏ = A(r) y + thirdSource(m)(r)`, `y(s) = 0` (`thirdVariation_apply`). It is defined
by its values on triples of basis vectors. -/
def thirdVariation (A : ℝ → Matrix X X ℝ) (Q₂ : ℝ → (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] X → ℝ)
    (Q₃ : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin 3 => X → ℝ) (X → ℝ)) (s t : ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 => X → ℝ) (X → ℝ) :=
  multilinOfBasis fun f => resp A (thirdSource A Q₂ Q₃ s fun l => Pi.single (f l) 1) s t

@[tmio T, powerlib_foundation] theorem thirdVariation_apply (hA : Continuous A)
    (hQ₂ : Continuous Q₂) (hQ₃ : Continuous Q₃) (s t : ℝ) (m : Fin 3 → X → ℝ) :
    thirdVariation A Q₂ Q₃ s t m = resp A (thirdSource A Q₂ Q₃ s m) s t := by
  have hc := continuous_thirdSource hA hQ₂ hQ₃ s
  let M : MultilinearMap ℝ (fun _ : Fin 3 => X → ℝ) (X → ℝ) :=
    { toFun := fun m => resp A (thirdSource A Q₂ Q₃ s m) s t
      map_update_add' := fun {inst} m i x y => by
        obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
        have h : thirdSource A Q₂ Q₃ s (update m i (x + y)) = fun r =>
            thirdSource A Q₂ Q₃ s (update m i x) r + thirdSource A Q₂ Q₃ s (update m i y) r :=
          funext (thirdSource_update_add s m i x y)
        simp only [h, resp_add hA (hc _) (hc _)]
      map_update_smul' := fun {inst} m i c x => by
        obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
        have h : thirdSource A Q₂ Q₃ s (update m i (c • x)) = fun r =>
            c • thirdSource A Q₂ Q₃ s (update m i x) r :=
          funext (thirdSource_update_smul s m i c x)
        simp only [h, resp_smul hA (hc _)] }
  exact multilinOfBasis_eq M m

@[tmio T, powerlib_foundation] theorem hasDerivAt_thirdVariation (hA : Continuous A)
    (hQ₂ : Continuous Q₂) (hQ₃ : Continuous Q₃) (s : ℝ) (m : Fin 3 → X → ℝ) (r : ℝ) :
    HasDerivAt (fun r => thirdVariation A Q₂ Q₃ s r m)
      (A r *ᵥ thirdVariation A Q₂ Q₃ s r m + thirdSource A Q₂ Q₃ s m r) r := by
  have h : (fun r => thirdVariation A Q₂ Q₃ s r m) = resp A (thirdSource A Q₂ Q₃ s m) s :=
    funext fun r => thirdVariation_apply hA hQ₂ hQ₃ s r m
  rw [h, thirdVariation_apply hA hQ₂ hQ₃ s r m]
  exact hasDerivAt_resp hA (continuous_thirdSource hA hQ₂ hQ₃ s m) s r

/-- The second variation by variation of constants:
`P₂(t)(e, f) = ∫ₛᵗ Φ(t, r) Q₂(r)(Φ(r, s) e, Φ(r, s) f) dr`. -/
@[tmio T, powerlib_foundation] theorem secondVariation_eq_integral (hA : Continuous A)
    (hQ₂ : Continuous Q₂) (s t : ℝ) (e f : X → ℝ) :
    secondVariation A Q₂ s t e f =
      ∫ r in s..t, transition A t r *ᵥ Q₂ r (transition A r s *ᵥ e) (transition A r s *ᵥ f) := by
  rw [secondVariation_apply hA hQ₂, resp_eq_integral]
  rfl

/-- The third variation by variation of constants:
`P₃(t)(m) = ∫ₛᵗ Φ(t, r) [Q₂(r)(Φ(r, s) m₀, P₂(r)(m₁, m₂)) + Q₂(r)(P₂(r)(m₀, m₁), Φ(r, s) m₂) +
Q₃(r)(Φ(r, s) m)] dr`. -/
@[tmio T, powerlib_foundation] theorem thirdVariation_eq_integral (hA : Continuous A)
    (hQ₂ : Continuous Q₂) (hQ₃ : Continuous Q₃) (s t : ℝ) (m : Fin 3 → X → ℝ) :
    thirdVariation A Q₂ Q₃ s t m = ∫ r in s..t, transition A t r *ᵥ
      (Q₂ r (transition A r s *ᵥ m 0) (secondVariation A Q₂ s r (m 1) (m 2)) +
        Q₂ r (secondVariation A Q₂ s r (m 0) (m 1)) (transition A r s *ᵥ m 2) +
        Q₃ r (fun l => transition A r s *ᵥ m l)) := by
  rw [thirdVariation_apply hA hQ₂ hQ₃, resp_eq_integral]
  rfl

/-! ## Taylor's theorem to order `N` -/

section ContDiff

open scoped Nat in
/-- **Taylor's theorem to order `N` with a remainder of order `N + 1`.** For `f` of class
`C^{N+1}` on the closed ball of radius `ρ` about `x` with `‖D^{N+1}f‖ ≤ B` there,
`‖f(x + u) − ∑_{k ≤ N} D^kf(x)(u, …, u)/k!‖ ≤ B/(N + 1)! ‖u‖^{N+1}` for `‖u‖ ≤ ρ` (Mathlib
`map_add_eq_sum_add_integral_iteratedFDeriv`, the integral remainder
`(1/N!) ∫₀¹ (1 − τ)^N D^{N+1}f(x + τ u)(u, …, u) dτ`). -/
@[tmio T, powerlib_foundation] theorem norm_taylor_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {N : ℕ}
    {f : E → F} {x : E} {ρ B : ℝ} (hf : ∀ y ∈ Metric.closedBall x ρ, ContDiffAt ℝ (N + 1) f y)
    (hB : ∀ y ∈ Metric.closedBall x ρ, ‖iteratedFDeriv ℝ (N + 1) f y‖ ≤ B) {u : E}
    (hu : ‖u‖ ≤ ρ) :
    ‖f (x + u) - ∑ k ∈ Finset.range (N + 1), (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ => u)‖ ≤
      B / (N + 1)! * ‖u‖ ^ (N + 1) := by
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, x + τ • u ∈ Metric.closedBall x ρ := fun τ hτ => by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hτ.1]
    nlinarith [norm_nonneg u, hτ.2]
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv (n := N) (x := x) (y := u) (f := f)
    (fun τ hτ => hf _ (hmem τ hτ))
  rw [hT, add_sub_cancel_left]
  have hbound : ∀ τ ∈ Ioc (0 : ℝ) 1,
      ‖(1 - τ) ^ N • iteratedFDeriv ℝ (N + 1) f (x + τ • u) (fun _ => u)‖ ≤
        (1 - τ) ^ N * (B * ‖u‖ ^ (N + 1)) := by
    intro τ hτ
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith [hτ.2]) N)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith [hτ.2]) N)
    refine ((iteratedFDeriv ℝ (N + 1) f (x + τ • u)).le_opNorm _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr
    exact hB _ (hmem τ ⟨hτ.1.le, hτ.2⟩)
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    zero_le_one (MeasureTheory.ae_of_all _ hbound)
    ((by fun_prop : Continuous fun τ : ℝ => (1 - τ) ^ N * (B * ‖u‖ ^ (N + 1))).intervalIntegrable
      0 1)
  have hval : ∫ τ in (0 : ℝ)..1, (1 - τ) ^ N * (B * ‖u‖ ^ (N + 1)) =
      B * ‖u‖ ^ (N + 1) / (N + 1) := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_left (fun τ => τ ^ N)]
    norm_num [integral_pow]
    ring
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (N ! : ℝ)⁻¹ * ‖∫ τ in (0 : ℝ)..1,
        (1 - τ) ^ N • iteratedFDeriv ℝ (N + 1) f (x + τ • u) (fun _ => u)‖
      ≤ (N ! : ℝ)⁻¹ * (B * ‖u‖ ^ (N + 1) / (N + 1)) := by rw [← hval]; gcongr
    _ = B / (N + 1)! * ‖u‖ ^ (N + 1) := by
        rw [Nat.factorial_succ]; push_cast; field_simp

end ContDiff

end powerlib.Periodic.PeriodMapTaylor
