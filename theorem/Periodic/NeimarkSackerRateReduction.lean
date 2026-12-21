import theorem.Periodic.NeimarkSackerHigherReduction
import theorem.Map.NeimarkSackerEscape

/-! # A pair of critical multipliers on `ℝⁿ`: the algebraic rate and the escape time

`theorem/Map/NeimarkSackerRate.lean` and `theorem/Map/NeimarkSackerEscape.lean` prove, for a
planar map in normal form with multipliers `μ, μ̄` (`|μ| = 1`), the algebraic rate
`k ‖Fᵏ x‖^{2M} → 1/(M |ρ_M|)` at a first negative radial coefficient and the escape-time bounds at
a first positive one. This module carries both to a fixed point `p` of a map `P` on `ℝⁿ` with the
critical pair split off and the rest of the spectrum inside the unit circle, and to the Poincaré
map of a periodic orbit, through the map restricted to the centre manifold
(`NeimarkSackerReduction.exists_reduced_map_of_candidate_pair_taylor`): the invariant surface
`x ↦ p + V x + y(x)` (`W ∘ y = 0`), the conjugacy `P(p + V x + y x) = p + V(r x) + y(r x)` on it,
and the asymptotic phase `ψ` with `‖Pᵏ(p + e) − p − (V(rᵏ ψ e) + y(rᵏ ψ e))‖ ≤ C ϑᵏ ‖e‖`.

* **The rate on `ℝⁿ`** (`ns_rate_of_candidate`): orbits starting on the surface stay on it and
  their centre coordinate `w_k = W(Pᵏ(p + V x + y x) − p)` has the rate of the planar normal
  form; every orbit starting near `p` either converges geometrically (its phase is `0`: the strong
  stable fibre of `p`) or has the same rate (`tendsto_mul_pow_of_shadow`: geometric shadowing does
  not change an algebraic rate); `p` is Lyapunov stable, and every orbit near `p` approaches the
  surface geometrically in its own centre coordinate,
  `‖Pᵏ(p + e) − p − (V w_k + y(w_k))‖ ≤ C ϑᵏ ‖e‖` (`y` is `1`-Lipschitz), so its full deviation
  is comparable to `‖w_k‖` once the algebraic part dominates.
* **The escape time on `ℝⁿ`** (`ns_escape_of_candidate`): at `ρ_j > 0`, the centre coordinate of
  an orbit starting on the surface leaves every small punctured disc, on the surface, with the
  exit-time bounds of `Map.NeimarkSackerEscape.escape_bounds`; the surface contains every point
  that ends orbit segments of every length in a small ball about `p` (the small full backward
  orbits; `mem_surface_of_backward`, from the geometric shadowing by the asymptotic phase and the
  `1`-Lipschitz `y`).
* **The periodic orbit** (`ns_rate_of_jet`): the same rate and dichotomy for a map of `Fin n → ℝ`
  with the hypotheses of `NeimarkSackerHigherReduction.orbit_of_neimarkSacker_higher` on the
  Poincaré map `Π` (the successive returns `Πᵏ ξ` to the section), read on `ℝⁿ` by
  `NeimarkSackerHigherReduction.euclid_candidate`; the escape time of the returns at a first
  positive coefficient likewise (`ns_escape_of_jet`).

Scope.
* The map semantics on `ℝⁿ = EuclideanSpace ℝ (Fin n)` with the hypotheses of
  `NeimarkSackerHigherReduction.neimarkSacker_higher_of_candidate` (the splitting `(V, W)`, a
  power of the deflated map of norm below one, non-resonance `μᵐ ≠ 1`, `m ≤ N + 1`, the expansion
  of order `N`, a candidate of order `N` and the planar expansion `Pf` as hypotheses; they are
  constructed in `theorem/Periodic/NeimarkSackerJetCandidate.lean`). `y` is the surface of the
  restricted map built there (a centre manifold of a cut-off map), not a canonical one; the
  escape theorems state the property that pins it down where the small full backward orbits fill
  a neighbourhood of `p` on a surface (a repelling centre): it contains them. For `nsField`
  (`c > 0`) the points of the invariant plane near `p` are such ends, so every surface with this
  property, that of `ns_escape_of_jet` included, is the plane near `p`
  (`NeimarkSackerCyclesRate.nsField_rate`; `ns_escape_of_jet` is instantiated for `nsField` in
  `NeimarkSackerCyclesRate.nsField_escape_surface`). For an attracting centre (`c < 0`) the
  property selects nothing: for `nsField` (every `p ≥ 1`) only `p` ends such segments, and the
  invariant graphs `y_κ` are distinct surfaces with the rate
  (`NeimarkSackerCyclesRate.nsField_centre_graphs`).
* The normal form is supplied by the caller: the theorems assert that `Pf` has one
  (`Map.NeimarkSackerHigher.exists_normalForm`) and give the rate and the escape time for every
  normal form `U, a, K` of `Pf`, so a caller who knows one in closed form (e.g. `Pf` itself already
  resonant, `U = z`) reads its radial coefficients directly, without comparing them with those
  of another normal form (`Map.NeimarkSackerEscape.radialCoeff_unique`).
* The rate is stated for the centre coordinate `W(Pᵏ(p + e) − p)`, the coordinate in which the
  planar normal form is written; along the surface `‖Pᵏ(p + e) − p‖` is comparable to it, and
  off it the geometric attraction to the surface (in the centre coordinate of the orbit itself)
  gives the comparison.
* The periodic orbit is treated at its Poincaré map: the rate is that of the returns to the
  section, `k ‖W(Πᵏ ξ − x_*(0))‖^{2j} → 1/(j |ρ_j|)`; its conversion to continuous time
  (bounded flight times, Grönwall) is `ReturnRate.rate_between_returns` (applied to `nsField` in
  `NeimarkSackerCyclesRate.nsField_rate`, from every start near the cycle); the escape time is
  that of the returns (`ns_escape_of_jet`; for `nsField`, whose invariant plane is an admissible
  surface, it is proved on that plane, also in continuous time, in
  `NeimarkSackerCyclesRate.nsField_rate`, where the surface of `ns_escape_of_jet` is shown to be
  that plane near `p` for `c > 0`). The return map of the flow examples `nsField` as a
  function on the section is `NeimarkSackerCyclesReturnMap.nsField_returnMap`, and on the
  section it is the smooth Poincaré map of the cut-off field
  (`NeimarkSackerCyclesReturnMap.nsField_poincareMap`); the remaining hypotheses here (splitting,
  candidate) are discharged for it, for every `p ≥ 1`, in `NeimarkSackerCyclesRate.nsField_rate`
  (`ρ_p = 4πc`, rate `1/(4πp|c|)`; `ℓ₁ = 2πc` for `p = 1`).
* Generic; nothing here describes a physical system (foundation).

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §4.7 (the Neimark–Sacker
normal form), §5.4 (the restricted map on the centre manifold); Carr, *Applications of Centre
Manifold Theory* (1981), Ch. 2 (the reduction principle and the asymptotic phase); the open items
of `theorem/Map/NeimarkSackerRate.lean` and `theorem/Map/NeimarkSackerEscape.lean` (Scope: no rate
for maps on `ℝⁿ` or for periodic orbits; "the reduction would carry it over through the
restricted map, not formalized"); wave-14 brief H5m, item 3 (whether the surface of
`ns_escape_of_jet` is the invariant plane for `nsField`: the small full backward orbits).

Results.
* Auxiliary: `tendsto_mul_pow_of_shadow`, `iterate_surface`, `restricted_normalForm`,
  `mem_surface_of_backward`, `iterate_euclidMap_sub` (private).
* **`ns_rate_of_candidate`**, **`ns_escape_of_candidate`** — the map on `ℝⁿ`.
* **`ns_rate_of_jet`**, **`ns_escape_of_jet`** — the Poincaré map of a periodic orbit, in
  coordinates `Fin n → ℝ`.

Corrections.
None: closes the open items named above (the rate and the escape time beyond the plane).

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

open Filter Topology Asymptotics ComplexConjugate

namespace powerlib.Periodic.NeimarkSackerRateReduction

open NeimarkSackerReduction NeimarkSackerHigherReduction Map.NeimarkSackerHigher
  Map.NeimarkSackerRate Map.NeimarkSackerEscape

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ## Two auxiliary facts -/

/-- A sequence shadowing another one at a geometric rate has the same algebraic rate:
if `k ‖v_k‖^m → L`, `‖v_k‖ ≤ B` and `‖u_k − v_k‖ ≤ C ϑᵏ` with `0 ≤ ϑ < 1`, then
`k ‖u_k‖^m → L`. -/
@[tmio T, powerlib_foundation] private theorem tendsto_mul_pow_of_shadow {u v : ℕ → ℝ²}
    {L C ϑ B : ℝ} {m : ℕ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hB : ∀ k, ‖v k‖ ≤ B)
    (hd : ∀ k, ‖u k - v k‖ ≤ C * ϑ ^ k)
    (hv : Tendsto (fun k : ℕ => (k : ℝ) * ‖v k‖ ^ m) atTop (𝓝 L)) :
    Tendsto (fun k : ℕ => (k : ℝ) * ‖u k‖ ^ m) atTop (𝓝 L) := by
  have hC : 0 ≤ C := by
    have := hd 0
    rw [pow_zero, mul_one] at this
    exact (norm_nonneg _).trans this
  have hK : ∀ k : ℕ, ‖(k : ℝ) * (‖u k‖ ^ m - ‖v k‖ ^ m)‖ ≤
      (C * m * (B + C) ^ (m - 1)) * ((k : ℝ) * ϑ ^ k) := by
    intro k
    have hϑk : ϑ ^ k ≤ 1 := pow_le_one₀ hϑ0 hϑ1.le
    have hϑk0 : 0 ≤ ϑ ^ k := pow_nonneg hϑ0 k
    have h1 := abs_pow_sub_pow_le (a := ‖u k‖) (b := ‖v k‖) (n := m)
    have h2 : |‖u k‖ - ‖v k‖| ≤ C * ϑ ^ k := (abs_norm_sub_norm_le _ _).trans (hd k)
    have hvB := hB k
    have huB : ‖u k‖ ≤ B + C := by
      have : ‖u k‖ ≤ ‖v k‖ + ‖u k - v k‖ := by
        calc ‖u k‖ = ‖v k + (u k - v k)‖ := by rw [add_sub_cancel]
          _ ≤ ‖v k‖ + ‖u k - v k‖ := norm_add_le _ _
      nlinarith [hd k]
    have hmax : max |‖u k‖| |‖v k‖| ≤ B + C := by
      rw [abs_norm, abs_norm]; exact max_le huB (by linarith)
    have h3 : max |‖u k‖| |‖v k‖| ^ (m - 1) ≤ (B + C) ^ (m - 1) :=
      pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) hmax _
    have h4 : |‖u k‖ ^ m - ‖v k‖ ^ m| ≤ C * ϑ ^ k * m * (B + C) ^ (m - 1) := by
      refine h1.trans ?_
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have := mul_le_mul_of_nonneg_right h2 hm0
      exact mul_le_mul this h3 (pow_nonneg ((abs_nonneg _).trans (le_max_left _ _)) _)
        (by positivity)
    rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast]
    calc (k : ℝ) * |‖u k‖ ^ m - ‖v k‖ ^ m| ≤ k * (C * ϑ ^ k * m * (B + C) ^ (m - 1)) :=
          mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg k)
      _ = C * m * (B + C) ^ (m - 1) * (k * ϑ ^ k) := by ring
  have h0 : Tendsto (fun k : ℕ => (k : ℝ) * (‖u k‖ ^ m - ‖v k‖ ^ m)) atTop (𝓝 0) :=
    squeeze_zero_norm hK (by
      simpa using (tendsto_self_mul_const_pow_of_lt_one hϑ0 hϑ1).const_mul
        (C * m * (B + C) ^ (m - 1)))
  have := hv.add h0
  rw [add_zero] at this
  exact this.congr fun k => by ring

/-- Orbits on an invariant surface: if `P(p + V x + y x) = p + V(r x) + y(r x)` whenever
`‖V x + y x‖ < ρ`, and the `r`-orbit of `x` is read inside that ball for `j < k`, then
`Pᵏ(p + V x + y x) = p + V(rᵏ x) + y(rᵏ x)`. -/
@[tmio T, powerlib_foundation] private theorem iterate_surface {P : ℝⁿ → ℝⁿ} {p : ℝⁿ}
    {V : ℝ² →L[ℝ] ℝⁿ} {y : ℝ² → ℝⁿ} {r : ℝ² → ℝ²} {ρ : ℝ}
    (hconj : ∀ x, ‖V x + y x‖ < ρ → P (p + (V x + y x)) = p + (V (r x) + y (r x)))
    {x : ℝ²} {k : ℕ} (hk : ∀ j < k, ‖V (r^[j] x) + y (r^[j] x)‖ < ρ) :
    P^[k] (p + (V x + y x)) = p + (V (r^[k] x) + y (r^[k] x)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih fun j hj => hk j (hj.trans (Nat.lt_succ_self k)), hconj _ (hk k (Nat.lt_succ_self k))]

/-! ## A fixed point of a map on `ℝⁿ` -/

section MapLevel

variable {M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {V : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {W : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- The restricted map `r` of `exists_reduced_map_of_candidate_pair_taylor` with its planar
expansion `cplx(r x) = Pf(cplx x) + O(‖x‖^{N+1})` and the existence of a normal form of `Pf`: the
common first part of the rate and the escape theorems. -/
@[tmio T, powerlib_foundation] private theorem restricted_normalForm {P : ℝⁿ → ℝⁿ}
    {p : ℝⁿ} {μ : ℂ} (hμ : ‖μ‖ = 1) {N : ℕ} (hN : 1 ≤ N)
    (hres : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → μ ^ m ≠ 1)
    (hP : HasStrictFDerivAt P M p) (hPp : P p = p) (hMV : ∀ x, M (V x) = V (Map.rotCLM μ x))
    (hWM : ∀ e, W (M e) = Map.rotCLM μ (W e)) (hWV : ∀ x, W (V x) = x) {m : ℕ} (hm : 0 < m)
    (hLm : ‖pairDeflate M V W (Map.rotCLM μ) ^ m‖ < 1) {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ}
    {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 N, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ (N + 1))
    {φ : ℝ² → ℝⁿ} (hφ : HasStrictFDerivAt φ (0 : ℝ² →L[ℝ] ℝⁿ) 0) (hφ0 : φ 0 = 0)
    (hWφ : ∀ x, W (φ x) = 0)
    (hD : (fun x : ℝ² => pairProj V W (P (p + (V x + φ x)) - p) -
      φ (W (P (p + (V x + φ x)) - p))) =O[𝓝 0] fun x => ‖x‖ ^ N)
    {Pf : MvPolynomial (Fin 2) ℂ} (hPf : OrdGE 2 (Pf - MvPolynomial.C μ * MvPolynomial.X 0))
    (hs : (fun x : ℝ² => Map.cplx (W (P (p + (V x + φ x)) - p)) - ev Pf (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ (N + 1)) :
    ∃ (r : ℝ² → ℝ²) (y : ℝ² → ℝⁿ),
      (∃ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ),
        OrdGE 2 (U - MvPolynomial.X 0) ∧ a 0 = μ ∧ (∀ k, N ≤ 2 * k → a k = 0) ∧
        (fun z => ev U (ev Pf z) - ev (nfPoly a N) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1))) ∧
      (fun x : ℝ² => Map.cplx (r x) - ev Pf (Map.cplx x)) =O[𝓝 0] (fun x => ‖x‖ ^ (N + 1)) ∧
      (Map.LocalAsymptoticStable r 0 → Map.LocalAsymptoticStable P p) ∧
      (fun x : ℝ² => y x - φ x) =O[𝓝 0] (fun x => ‖x‖ ^ N) ∧ (∀ x, W (y x) = 0) ∧
      LipschitzWith 1 y ∧ r 0 = 0 ∧ y 0 = 0 ∧
      ∃ δ₃ > 0, ∃ ρ > 0, (∀ z : ℝ², ‖z‖ < δ₃ → ‖V z + y z‖ < ρ) ∧
        (∀ x, ‖V x + y x‖ < ρ → P (p + (V x + y x)) = p + (V (r x) + y (r x))) ∧
        ∃ ψ : ℝⁿ → ℝ², ∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ (∀ e, ‖ψ e‖ ≤ C * ‖e‖) ∧
          ∀ e k, (∀ j < k, ‖P^[j] (p + e) - p‖ < ρ) →
            ‖P^[k] (p + e) - p - (V (r^[k] (ψ e)) + y (r^[k] (ψ e)))‖ ≤ C * ϑ ^ k * ‖e‖ := by
  obtain ⟨hAn, hAs⟩ := rotCLM_spec hμ
  obtain ⟨r, hrO, hLAS, -, y, hy, hyL, hWy, hy0, hr0, -, ρ, hρ, hcj, hph⟩ :=
    exists_reduced_map_of_candidate_pair_taylor (q := N) hP hPp hMV hWM hWV hAn hAs hm hLm hρ₀
      hTay hφ hφ0 hWφ hN hD
  have hF : (fun x : ℝ² => Map.cplx (r x) - ev Pf (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ (N + 1) := by
    have h1 : (fun x : ℝ² => Map.cplx (r x) - Map.cplx (W (P (p + (V x + φ x)) - p))) =O[𝓝 0]
        fun x => ‖x‖ ^ (N + 1) := by
      refine (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)).trans hrO
      rw [one_mul, ← Map.cplx_sub, Map.norm_cplx]
    exact (h1.add hs).congr_left fun x => by ring
  obtain ⟨U, a, hU, ha0, haz, R, hR, hid⟩ := exists_normalForm hμ hN hres hPf
  have hz : (fun z : ℂ => z) =O[𝓝 0] fun z => ‖z‖ := (isBigO_refl _ _).norm_right
  have hconjP : (fun z => ev U (ev Pf z) - ev (nfPoly a N) (ev U z)) =O[𝓝 0]
      fun z => ‖z‖ ^ (N + 1) := by
    simp_rw [hid]; exact isBigO_ev hR hz tendsto_id
  have hVn := norm_nonneg V
  refine ⟨r, y, ⟨U, a, hU, ha0, haz, hconjP⟩, hF, hLAS, hy, hWy, hyL, hr0, hy0,
    ρ / (‖V‖ + 1), by positivity, ρ, hρ, fun z hz => ?_, hcj, hph⟩
  have hyz : ‖y z‖ ≤ ‖z‖ := by
    have : ‖y z - y 0‖ ≤ (1 : NNReal) * ‖z - 0‖ := hyL.norm_sub_le z 0
    rwa [hy0, sub_zero, sub_zero, NNReal.coe_one, one_mul] at this
  have h1 : ‖V z + y z‖ ≤ (‖V‖ + 1) * ‖z‖ := by
    have := V.le_opNorm z
    calc ‖V z + y z‖ ≤ ‖V z‖ + ‖y z‖ := norm_add_le _ _
      _ ≤ (‖V‖ + 1) * ‖z‖ := by linarith
  have h2 : (‖V‖ + 1) * ‖z‖ < ρ := by
    rw [lt_div_iff₀ (by positivity)] at hz; linarith
  exact h1.trans_lt h2

/-- **The algebraic rate of a map on `ℝⁿ` at a first negative radial coefficient.** Under the
hypotheses of `NeimarkSackerHigherReduction.neimarkSacker_higher_of_candidate`, the planar
expansion `Pf` has a normal form, and the invariant surface `x ↦ p + V x + y(x)`
(`y = φ + O(‖x‖^N)`, `W ∘ y = 0`) of the restricted map satisfies, for **every** normal form
`U, a, K` of `Pf` supplied by the caller (`U − z` of order two, `a₀ = μ`,
`U ∘ Pf − nfPoly a K ∘ U = O(|z|^{N+1})`), at every first negative radial coefficient
`ρ_j = radialCoeff a K j < 0` (`2j + 1 ≤ N`, `ρ₁ = … = ρ_{j−1} = 0`): there is `δ > 0` such that
* every orbit starting on the surface at `0 < ‖x‖ < δ` stays on it, and its centre coordinate
  `w_k = W(Pᵏ(p + V x + y x) − p)` obeys `k ‖w_k‖^{2j} → 1/(j |ρ_j|)`;
* every orbit starting at `‖e‖ < δ` either converges geometrically,
  `‖Pᵏ(p + e) − p‖ ≤ C ϑᵏ` (`ϑ < 1`: the strong stable fibre of `p`), or has the same algebraic
  rate `k ‖W(Pᵏ(p + e) − p)‖^{2j} → 1/(j |ρ_j|)` (it shadows the surface orbit of its
  asymptotic phase at a geometric rate);
* `p` is Lyapunov stable (`Map.LyapunovStable`), and every orbit starting at `‖e‖ < δ`
  approaches the surface geometrically in its own centre coordinate `w_k = W(Pᵏ(p + e) − p)`:
  `‖Pᵏ(p + e) − p − (V w_k + y(w_k))‖ ≤ C ϑᵏ ‖e‖`, one `C`, `ϑ < 1` for all `e`. -/
@[tmio T, powerlib_foundation] theorem ns_rate_of_candidate {P : ℝⁿ → ℝⁿ}
    {p : ℝⁿ} {μ : ℂ} (hμ : ‖μ‖ = 1) {N : ℕ} (hN : 1 ≤ N)
    (hres : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → μ ^ m ≠ 1)
    (hP : HasStrictFDerivAt P M p) (hPp : P p = p) (hMV : ∀ x, M (V x) = V (Map.rotCLM μ x))
    (hWM : ∀ e, W (M e) = Map.rotCLM μ (W e)) (hWV : ∀ x, W (V x) = x) {m : ℕ} (hm : 0 < m)
    (hLm : ‖pairDeflate M V W (Map.rotCLM μ) ^ m‖ < 1) {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ}
    {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 N, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ (N + 1))
    {φ : ℝ² → ℝⁿ} (hφ : HasStrictFDerivAt φ (0 : ℝ² →L[ℝ] ℝⁿ) 0) (hφ0 : φ 0 = 0)
    (hWφ : ∀ x, W (φ x) = 0)
    (hD : (fun x : ℝ² => pairProj V W (P (p + (V x + φ x)) - p) -
      φ (W (P (p + (V x + φ x)) - p))) =O[𝓝 0] fun x => ‖x‖ ^ N)
    {Pf : MvPolynomial (Fin 2) ℂ} (hPf : OrdGE 2 (Pf - MvPolynomial.C μ * MvPolynomial.X 0))
    (hs : (fun x : ℝ² => Map.cplx (W (P (p + (V x + φ x)) - p)) - ev Pf (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ (N + 1)) :
    ∃ y : ℝ² → ℝⁿ,
      (fun x : ℝ² => y x - φ x) =O[𝓝 0] (fun x => ‖x‖ ^ N) ∧ (∀ x, W (y x) = 0) ∧
      (∃ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ),
        OrdGE 2 (U - MvPolynomial.X 0) ∧ a 0 = μ ∧ (∀ k, N ≤ 2 * k → a k = 0) ∧
        (fun z => ev U (ev Pf z) - ev (nfPoly a N) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1))) ∧
      ∀ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ) (K : ℕ), OrdGE 2 (U - MvPolynomial.X 0) →
        a 0 = μ →
        (fun z => ev U (ev Pf z) - ev (nfPoly a K) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1)) →
      ∀ j : ℕ, 1 ≤ j → 2 * j + 1 ≤ N → (∀ i, 1 ≤ i → i < j → radialCoeff a K i = 0) →
        radialCoeff a K j < 0 → ∃ δ > 0,
          (∀ x : ℝ², x ≠ 0 → ‖x‖ < δ →
            (∀ k, P^[k] (p + (V x + y x)) - p = V (W (P^[k] (p + (V x + y x)) - p)) +
              y (W (P^[k] (p + (V x + y x)) - p))) ∧
            Tendsto (fun k : ℕ => (k : ℝ) * ‖W (P^[k] (p + (V x + y x)) - p)‖ ^ (2 * j))
              atTop (𝓝 (1 / (j * -radialCoeff a K j)))) ∧
          Map.LyapunovStable P p ∧
          (∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∀ e : ℝⁿ, ‖e‖ < δ → ∀ k,
            ‖P^[k] (p + e) - p - (V (W (P^[k] (p + e) - p)) + y (W (P^[k] (p + e) - p)))‖ ≤
              C * ϑ ^ k * ‖e‖) ∧
          ∀ e : ℝⁿ, ‖e‖ < δ →
            (∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∀ k, ‖P^[k] (p + e) - p‖ ≤ C * ϑ ^ k) ∨
            Tendsto (fun k : ℕ => (k : ℝ) * ‖W (P^[k] (p + e) - p)‖ ^ (2 * j)) atTop
              (𝓝 (1 / (j * -radialCoeff a K j))) := by
  obtain ⟨r, y, hNF, hF, hLAS, hy, hWy, hyL, hr0, hy0, δ₃, hδ₃, ρ, hρ, hδρ, hcj, ψ, C, ϑ, hϑ0,
    hϑ1, hψ, hsh⟩ := restricted_normalForm hμ hN hres hP hPp hMV hWM hWV hm hLm hρ₀ hTay hφ hφ0
    hWφ hD hPf hs
  refine ⟨y, hy, hWy, hNF, fun U a K hU ha0 hconjP j hj hjN hρj hneg => ?_⟩
  obtain ⟨hstep, hconj⟩ := conj_of_expansion hPf hF hU hconjP
  have hrLAS := (neimarkSacker_of_normalForm hμ hU ha0 hstep hconj hj hjN hρj).1 hneg
  have hPLS := (hLAS hrLAS).1
  obtain ⟨δa, hδa, hra⟩ := hrLAS.1 δ₃ hδ₃
  obtain ⟨δb, hδb, hPb⟩ := hPLS ρ hρ
  obtain ⟨δ₂, hδ₂, ht⟩ := ns_rate_tendsto hμ hU ha0 hstep hconj hj hjN hρj hneg
  set δ₀ := min δa δ₂ with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min hδa hδ₂
  have hC1 : 0 < |C| + 1 := by positivity
  -- the surface orbit and its centre coordinate
  have hsurf : ∀ x : ℝ², ‖x‖ < δa → ∀ k, P^[k] (p + (V x + y x)) - p =
      V (r^[k] x) + y (r^[k] x) ∧ W (P^[k] (p + (V x + y x)) - p) = r^[k] x := by
    intro x hx k
    have hk : ∀ i < k, ‖V (r^[i] x) + y (r^[i] x)‖ < ρ := fun i _ =>
      hδρ _ (by simpa using hra x (by simpa using hx) i)
    have he := iterate_surface hcj hk
    have h1 : P^[k] (p + (V x + y x)) - p = V (r^[k] x) + y (r^[k] x) := by
      rw [he, add_sub_cancel_left]
    refine ⟨h1, ?_⟩
    rw [h1, map_add, hWV, hWy, add_zero]
  refine ⟨min δ₀ (min δb (δ₀ / (|C| + 1))), lt_min hδ₀0 (lt_min hδb (div_pos hδ₀0 hC1)),
    fun x hx0 hx => ?_, hPLS, ⟨(1 + ‖V‖ * ‖W‖ + ‖W‖) * C, ϑ, hϑ0, hϑ1, fun e he k => ?_⟩,
    fun e he => ?_⟩
  · have hxa : ‖x‖ < δa := hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hx2 : ‖x‖ < δ₂ := hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    refine ⟨fun k => ?_, ?_⟩
    · rw [(hsurf x hxa k).2]; exact (hsurf x hxa k).1
    · refine (ht x hx0 hx2).2.congr fun k => ?_
      rw [(hsurf x hxa k).2]
  · -- every orbit near `p` approaches the surface at a geometric rate
    have heb : ‖e‖ < δb := he.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hd := hsh e k fun i _ => hPb (p + e) (by rwa [add_sub_cancel_left]) i
    set D := P^[k] (p + e) - p
    set v := r^[k] (ψ e)
    set d := D - (V v + y v) with hd'
    have hWD : W D = v + W d := by
      have hDd : D = d + (V v + y v) := by rw [hd']; abel
      rw [hDd, map_add, map_add, hWV, hWy]; abel
    have hid : D - (V (W D) + y (W D)) = d - V (W d) + (y v - y (W D)) := by
      rw [hd', show V (W D) = V v + V (W (D - (V v + y v))) by rw [hWD, map_add]]; abel
    have hy1 : ‖y v - y (W D)‖ ≤ ‖W‖ * ‖d‖ := by
      have h := hyL.norm_sub_le v (W D)
      have hvW : v - W D = -W d := by rw [hWD]; abel
      rw [NNReal.coe_one, one_mul, hvW, norm_neg] at h
      exact h.trans (W.le_opNorm d)
    have hVW : ‖V (W d)‖ ≤ ‖V‖ * ‖W‖ * ‖d‖ :=
      (V.le_opNorm _).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (W.le_opNorm d) (norm_nonneg _))
    rw [hid]
    calc ‖d - V (W d) + (y v - y (W D))‖ ≤ ‖d‖ + ‖V‖ * ‖W‖ * ‖d‖ + ‖W‖ * ‖d‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by linarith)) hy1)
      _ = (1 + ‖V‖ * ‖W‖ + ‖W‖) * ‖d‖ := by ring
      _ ≤ (1 + ‖V‖ * ‖W‖ + ‖W‖) * (C * ϑ ^ k * ‖e‖) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ = (1 + ‖V‖ * ‖W‖ + ‖W‖) * C * ϑ ^ k * ‖e‖ := by ring
  · have heb : ‖e‖ < δb := he.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hec : ‖e‖ < δ₀ / (|C| + 1) := he.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hball : ∀ k, ‖P^[k] (p + e) - p‖ < ρ := fun k =>
      hPb (p + e) (by rwa [add_sub_cancel_left]) k
    have hb := fun k => hsh e k fun i _ => hball i
    have hψe : ‖ψ e‖ < δ₀ := by
      have h1 := hψ e
      have h2 : C * ‖e‖ ≤ (|C| + 1) * ‖e‖ :=
        mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (norm_nonneg e)
      have h3 : (|C| + 1) * ‖e‖ < δ₀ := by rwa [lt_div_iff₀ hC1, mul_comm] at hec
      linarith
    by_cases h0 : ψ e = 0
    · left
      refine ⟨C * ‖e‖, ϑ, hϑ0, hϑ1, fun k => ?_⟩
      have := hb k
      rw [h0, Function.iterate_fixed hr0, hy0, map_zero, add_zero, sub_zero] at this
      linarith
    · right
      have hxa : ‖ψ e‖ < δa := hψe.trans_le (min_le_left _ _)
      have hx2 : ‖ψ e‖ < δ₂ := hψe.trans_le (min_le_right _ _)
      refine tendsto_mul_pow_of_shadow (v := fun k => r^[k] (ψ e)) (B := δ₃)
        (C := ‖W‖ * (C * ‖e‖)) hϑ0 hϑ1 (fun k => ?_) (fun k => ?_) (ht (ψ e) h0 hx2).2
      · have := hra (ψ e) (by simpa using hxa) k
        rw [sub_zero] at this
        exact this.le
      · have h1 : W (P^[k] (p + e) - p) - r^[k] (ψ e) =
            W (P^[k] (p + e) - p - (V (r^[k] (ψ e)) + y (r^[k] (ψ e)))) := by
          rw [map_sub W (P^[k] (p + e) - p), map_add, hWV, hWy, add_zero]
        rw [h1]
        calc ‖W (P^[k] (p + e) - p - (V (r^[k] (ψ e)) + y (r^[k] (ψ e))))‖
            ≤ ‖W‖ * ‖P^[k] (p + e) - p - (V (r^[k] (ψ e)) + y (r^[k] (ψ e)))‖ := W.le_opNorm _
          _ ≤ ‖W‖ * (C * ϑ ^ k * ‖e‖) := mul_le_mul_of_nonneg_left (hb k) (norm_nonneg _)
          _ = ‖W‖ * (C * ‖e‖) * ϑ ^ k := by ring

/-- **The surface contains the small full backward orbits.** If every orbit segment of `P` that
stays in the ball of radius `ρ` about `p` is shadowed at a geometric rate by an orbit on the
`1`-Lipschitz surface `x ↦ p + V x + y(x)` (`W ∘ y = 0`, `W V = I`), then every point `q` that is
the end `Pᵏ(p + e) = q` of such segments for every length `k` lies on the surface. -/
@[tmio T, powerlib_foundation] private theorem mem_surface_of_backward {P : ℝⁿ → ℝⁿ} {p : ℝⁿ}
    (hWV : ∀ x, W (V x) = x) {y : ℝ² → ℝⁿ} (hWy : ∀ x, W (y x) = 0) (hyL : LipschitzWith 1 y)
    {r : ℝ² → ℝ²} {ψ : ℝⁿ → ℝ²} {C ϑ ρ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1)
    (hph : ∀ e k, (∀ j < k, ‖P^[j] (p + e) - p‖ < ρ) →
      ‖P^[k] (p + e) - p - (V (r^[k] (ψ e)) + y (r^[k] (ψ e)))‖ ≤ C * ϑ ^ k * ‖e‖)
    {q : ℝⁿ} (hq : ∀ k, ∃ e, (∀ j < k, ‖P^[j] (p + e) - p‖ < ρ) ∧ P^[k] (p + e) = q) :
    q - p = V (W (q - p)) + y (W (q - p)) := by
  set v := q - p with hv
  set w := W v with hw
  set B := (1 + (‖V‖ + 1) * ‖W‖) * (|C| * ρ) with hB
  have hbd : ∀ k, ‖v - (V w + y w)‖ ≤ B * ϑ ^ (k + 1) := by
    intro k
    obtain ⟨e, he, hk⟩ := hq (k + 1)
    have he0 : ‖e‖ < ρ := by simpa using he 0 (Nat.succ_pos k)
    set a := r^[k + 1] (ψ e) with ha
    set D := v - (V a + y a) with hD
    have hD' : ‖D‖ ≤ |C| * ρ * ϑ ^ (k + 1) := by
      have h := hph e (k + 1) he
      rw [hk] at h
      calc ‖D‖ ≤ C * ϑ ^ (k + 1) * ‖e‖ := h
        _ ≤ |C| * ϑ ^ (k + 1) * ρ := by
            have h1 : C * ϑ ^ (k + 1) ≤ |C| * ϑ ^ (k + 1) :=
              mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hϑ0 _)
            have h2 : 0 ≤ |C| * ϑ ^ (k + 1) := mul_nonneg (abs_nonneg C) (pow_nonneg hϑ0 _)
            nlinarith [norm_nonneg e]
        _ = |C| * ρ * ϑ ^ (k + 1) := by ring
    have hwa : w - a = W D := by rw [hD, map_sub, map_add, hWV, hWy, add_zero]
    have hwa' : ‖w - a‖ ≤ ‖W‖ * ‖D‖ := by rw [hwa]; exact W.le_opNorm D
    have hya : ‖y a - y w‖ ≤ ‖w - a‖ := by
      have := hyL.norm_sub_le a w
      rwa [NNReal.coe_one, one_mul, norm_sub_rev a w] at this
    have hVa : ‖V (a - w)‖ ≤ ‖V‖ * ‖w - a‖ := by rw [norm_sub_rev w a]; exact V.le_opNorm _
    have e : v - (V w + y w) = D + V (a - w) + (y a - y w) := by
      rw [hD, map_sub]; abel
    rw [e]
    calc ‖D + V (a - w) + (y a - y w)‖ ≤ ‖D‖ + ‖V (a - w)‖ + ‖y a - y w‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ ‖D‖ + ‖V‖ * (‖W‖ * ‖D‖) + ‖W‖ * ‖D‖ := by
          gcongr
          · exact hVa.trans (mul_le_mul_of_nonneg_left hwa' (norm_nonneg _))
          · exact hya.trans hwa'
      _ = (1 + (‖V‖ + 1) * ‖W‖) * ‖D‖ := by ring
      _ ≤ (1 + (‖V‖ + 1) * ‖W‖) * (|C| * ρ * ϑ ^ (k + 1)) := by gcongr
      _ = B * ϑ ^ (k + 1) := by rw [hB]; ring
  have ht : Tendsto (fun k : ℕ => B * ϑ ^ (k + 1)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hϑ0 hϑ1).comp (tendsto_add_atTop_nat 1)
    simpa using h.const_mul B
  have h0 : ‖v - (V w + y w)‖ ≤ 0 := ge_of_tendsto' ht hbd
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- **The escape time of a map on `ℝⁿ` at a first positive radial coefficient.** Under the
hypotheses of `NeimarkSackerHigherReduction.neimarkSacker_higher_of_candidate`, `Pf` has a normal
form, and for the invariant surface `x ↦ p + V x + y(x)` of the restricted map and **every** normal
form `U, a, K` of `Pf` supplied by the caller (as in `ns_rate_of_candidate`): at every
first positive radial coefficient `ρ_j > 0` (`2j + 1 ≤ N`, `ρ₁ = … = ρ_{j−1} = 0`) and for every
`0 < ε < 1` there is `r₀ > 0` such that for every radius `0 < s ≤ r₀` and every `0 < ‖x‖ < s` the
centre coordinate `w_i = W(Pⁱ(p + V x + y x) − p)` of the orbit leaves the punctured disc
`0 < ‖w‖ < s`; at every exit time `T` the orbit has stayed on the surface
(`Pⁱ(p + V x + y x) = p + V w_i + y(w_i)`, `i ≤ T`) and
`V(x)^{−j} − (4/s²)^j ≤ (1 + ε) j ρ_j T`, `(1 − ε) j ρ_j (T − 1) ≤ V(x)^{−j}`
(`V = NeimarkSackerRate.nfSq U`, `Map.NeimarkSackerEscape.escape_bounds` for the restricted
map). The surface contains the small full backward orbits: there is `ρ > 0` such that every `q`
with `Pᵏ(p + e) = q` for orbit segments in the ball of radius `ρ` about `p` of every length `k`
lies on it, `q − p = V(W(q − p)) + y(W(q − p))` (`mem_surface_of_backward`). -/
@[tmio T, powerlib_foundation] theorem ns_escape_of_candidate {P : ℝⁿ → ℝⁿ}
    {p : ℝⁿ} {μ : ℂ} (hμ : ‖μ‖ = 1) {N : ℕ} (hN : 1 ≤ N)
    (hres : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → μ ^ m ≠ 1)
    (hP : HasStrictFDerivAt P M p) (hPp : P p = p) (hMV : ∀ x, M (V x) = V (Map.rotCLM μ x))
    (hWM : ∀ e, W (M e) = Map.rotCLM μ (W e)) (hWV : ∀ x, W (V x) = x) {m : ℕ} (hm : 0 < m)
    (hLm : ‖pairDeflate M V W (Map.rotCLM μ) ^ m‖ < 1) {Pj : FormalMultilinearSeries ℝ ℝⁿ ℝⁿ}
    {K ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖P (p + e) - p - M e - ∑ j ∈ Finset.Icc 2 N, Pj j (fun _ => e)‖ ≤
      K * ‖e‖ ^ (N + 1))
    {φ : ℝ² → ℝⁿ} (hφ : HasStrictFDerivAt φ (0 : ℝ² →L[ℝ] ℝⁿ) 0) (hφ0 : φ 0 = 0)
    (hWφ : ∀ x, W (φ x) = 0)
    (hD : (fun x : ℝ² => pairProj V W (P (p + (V x + φ x)) - p) -
      φ (W (P (p + (V x + φ x)) - p))) =O[𝓝 0] fun x => ‖x‖ ^ N)
    {Pf : MvPolynomial (Fin 2) ℂ} (hPf : OrdGE 2 (Pf - MvPolynomial.C μ * MvPolynomial.X 0))
    (hs : (fun x : ℝ² => Map.cplx (W (P (p + (V x + φ x)) - p)) - ev Pf (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ (N + 1)) :
    ∃ y : ℝ² → ℝⁿ,
      (fun x : ℝ² => y x - φ x) =O[𝓝 0] (fun x => ‖x‖ ^ N) ∧ (∀ x, W (y x) = 0) ∧
      (∃ ρ > 0, ∀ q : ℝⁿ, (∀ k, ∃ e, (∀ j < k, ‖P^[j] (p + e) - p‖ < ρ) ∧ P^[k] (p + e) = q) →
        q - p = V (W (q - p)) + y (W (q - p))) ∧
      (∃ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ),
        OrdGE 2 (U - MvPolynomial.X 0) ∧ a 0 = μ ∧ (∀ k, N ≤ 2 * k → a k = 0) ∧
        (fun z => ev U (ev Pf z) - ev (nfPoly a N) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1))) ∧
      ∀ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ) (K : ℕ), OrdGE 2 (U - MvPolynomial.X 0) →
        a 0 = μ →
        (fun z => ev U (ev Pf z) - ev (nfPoly a K) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1)) →
      ∀ j : ℕ, 1 ≤ j → 2 * j + 1 ≤ N → (∀ i, 1 ≤ i → i < j → radialCoeff a K i = 0) →
        0 < radialCoeff a K j → ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ r₀ > 0, ∀ s, 0 < s → s ≤ r₀ → ∀ x : ℝ², x ≠ 0 → ‖x‖ < s →
          (∃ T : ℕ, (∀ i < T, W (P^[i] (p + (V x + y x)) - p) ≠ 0 ∧
              ‖W (P^[i] (p + (V x + y x)) - p)‖ < s) ∧
            ¬ (W (P^[T] (p + (V x + y x)) - p) ≠ 0 ∧ ‖W (P^[T] (p + (V x + y x)) - p)‖ < s)) ∧
          ∀ T : ℕ, (∀ i < T, W (P^[i] (p + (V x + y x)) - p) ≠ 0 ∧
              ‖W (P^[i] (p + (V x + y x)) - p)‖ < s) →
            ¬ (W (P^[T] (p + (V x + y x)) - p) ≠ 0 ∧ ‖W (P^[T] (p + (V x + y x)) - p)‖ < s) →
            (∀ i ≤ T, P^[i] (p + (V x + y x)) - p = V (W (P^[i] (p + (V x + y x)) - p)) +
              y (W (P^[i] (p + (V x + y x)) - p))) ∧
            (nfSq U x ^ j)⁻¹ - (4 / s ^ 2) ^ j ≤ (1 + ε) * (j * radialCoeff a K j) * T ∧
            (1 - ε) * (j * radialCoeff a K j) * (T - 1) ≤ (nfSq U x ^ j)⁻¹ := by
  obtain ⟨r, y, hNF, hF, -, hy, hWy, hyL, -, -, δ₃, hδ₃, ρ, hρ, hδρ, hcj, ψ, C, ϑ, hϑ0, hϑ1, -,
    hph⟩ := restricted_normalForm hμ hN hres hP hPp hMV hWM hWV hm hLm hρ₀ hTay hφ hφ0 hWφ hD hPf hs
  refine ⟨y, hy, hWy, ⟨ρ, hρ, fun q hq => mem_surface_of_backward hWV hWy hyL hϑ0 hϑ1 hph hq⟩, hNF,
    fun U a K hU ha0 hconjP j hj hjN hρj hpos ε hε hε1 => ?_⟩
  obtain ⟨hstep, hconj⟩ := conj_of_expansion hPf hF hU hconjP
  obtain ⟨r₀, hr₀, hesc⟩ := escape_bounds hμ hU ha0 hstep hconj hj hjN hρj hpos hε hε1
  refine ⟨min r₀ δ₃, lt_min hr₀ hδ₃, fun s hs hsr x hx0 hxs => ?_⟩
  have hsδ : s ≤ δ₃ := hsr.trans (min_le_right _ _)
  obtain ⟨hex, hbd⟩ := hesc s hs (hsr.trans (min_le_left _ _)) x hx0 hxs
  -- while the reduced orbit stays in the disc, the orbit of `P` is on the surface
  have key : ∀ i, (∀ l < i, ‖r^[l] x‖ < s) →
      P^[i] (p + (V x + y x)) - p = V (r^[i] x) + y (r^[i] x) ∧
        W (P^[i] (p + (V x + y x)) - p) = r^[i] x := by
    intro i hi
    have he := iterate_surface hcj fun l hl => hδρ _ ((hi l hl).trans_le hsδ)
    have h1 : P^[i] (p + (V x + y x)) - p = V (r^[i] x) + y (r^[i] x) := by
      rw [he, add_sub_cancel_left]
    refine ⟨h1, ?_⟩
    rw [h1, map_add, hWV, hWy, add_zero]
  refine ⟨?_, fun T hT hTn => ?_⟩
  · obtain ⟨T, hT, hTn⟩ := hex
    have hpre : ∀ i ≤ T, ∀ l < i, ‖r^[l] x‖ < s := fun i hi l hl => (hT l (by omega)).2
    refine ⟨T, fun i hi => ?_, ?_⟩
    · rw [(key i (hpre i hi.le)).2]; exact hT i hi
    · rw [(key T (hpre T le_rfl)).2]; exact hTn
  · have hpre : ∀ i, i ≤ T → ∀ l < i, ‖r^[l] x‖ < s := by
      intro i
      induction i with
      | zero => intro _ l hl; exact absurd hl (Nat.not_lt_zero _)
      | succ i ih =>
        intro hi l hl
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | hl
        · exact ih (by omega) l hl
        · subst hl
          have := (hT l (by omega)).2
          rwa [(key l (ih (by omega))).2] at this
    have hTr : ∀ i < T, r^[i] x ≠ 0 ∧ ‖r^[i] x‖ < s := fun i hi => by
      rw [← (key i (hpre i hi.le)).2]; exact hT i hi
    have hTnr : ¬ (r^[T] x ≠ 0 ∧ ‖r^[T] x‖ < s) := by
      rw [← (key T (hpre T le_rfl)).2]; exact hTn
    obtain ⟨b1, b2⟩ := hbd T hTr hTnr
    refine ⟨fun i hi => ?_, b1, b2⟩
    rw [(key i (hpre i hi)).2]
    exact (key i (hpre i hi)).1

end MapLevel

/-! ## A periodic orbit: the Poincaré map in coordinates -/

section OrbitLevel

open Matrix FlipOrbit

local notation "εE" => EuclideanSpace.equiv (Fin n) ℝ

/-- Iterates of a map of `Fin n → ℝ` read on `ℝⁿ`, from the fixed point:
`(ε⁻¹ F ε)ᵏ(ε⁻¹ p + ε⁻¹ z) − ε⁻¹ p = ε⁻¹ (Fᵏ(p + z) − p)`. -/
@[tmio T, powerlib_foundation] private theorem iterate_euclidMap_sub
    (F : (Fin n → ℝ) → Fin n → ℝ) (p z : Fin n → ℝ) (k : ℕ) :
    (euclidMap F)^[k] ((εE).symm p + (εE).symm z) - (εE).symm p =
      (εE).symm (F^[k] (p + z) - p) := by
  rw [iterate_euclidMap, ← map_add, ContinuousLinearEquiv.apply_symm_apply, map_sub]

/-- **The algebraic rate along a periodic orbit, at the Poincaré map.** Let `F` be a map of
`Fin n → ℝ` with the hypotheses of `NeimarkSackerHigherReduction.orbit_of_neimarkSacker_higher`
on the Poincaré map `Π` (`F p = p`, `DF(p) = Mm`, the centre plane split off by `V`, `W` with
`A = rotCLM μ`, `|μ| = 1`, `μᵐ ≠ 1` for `1 ≤ m ≤ N + 1`, `Lm = Mm − V A W` Schur stable, the
expansion of order `N`, a candidate `φ` with defect `O(‖x‖^N)` for the Taylor polynomial, the
planar expansion `Pf`). Then `Pf` has a normal form, and an invariant surface
`x ↦ p + V x + y(x)` (`y = φ + O(‖x‖^N)`, `W ∘ y = 0`) satisfies, for every normal form
`U, a, K` of `Pf` supplied by the caller, at every first negative radial coefficient
`ρ_j < 0` (`2j + 1 ≤ N`): there is `δ > 0` such that the successive returns
`Fᵏ(p + V x + y x)` from the surface at `0 < ‖x‖ < δ` stay on it with
`k ‖W(Fᵏ(p + V x + y x) − p)‖^{2j} → 1/(j |ρ_j|)`, and every return sequence from `‖e‖ < δ`
either converges geometrically or has the same rate; the returns are Lyapunov stable (every
`ε > 0` has an `η > 0` with `‖Fᵏ(p + e) − p‖ < ε` for all `k` once `‖e‖ < η`), and approach
the surface geometrically, `‖Fᵏ(p + e) − p − (V w_k + y(w_k))‖ ≤ C ϑᵏ ‖e‖`,
`w_k = W(Fᵏ(p + e) − p)` (`ns_rate_of_candidate` for `FlipOrbit.euclidMap F`,
`NeimarkSackerHigherReduction.euclid_candidate`). -/
@[tmio T, powerlib_foundation] theorem ns_rate_of_jet {F : (Fin n → ℝ) → Fin n → ℝ}
    {p : Fin n → ℝ} {Mm : Matrix (Fin n) (Fin n) ℝ} (hPp : F p = p)
    (hPD : HasStrictFDerivAt F (Matrix.toLin' Mm).toContinuousLinearMap p) {μ : ℂ}
    (hμ : ‖μ‖ = 1) {N : ℕ} (hN : 1 ≤ N) (hres : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → μ ^ m ≠ 1)
    {V : ℝ² →L[ℝ] (Fin n → ℝ)} {W : (Fin n → ℝ) →L[ℝ] ℝ²}
    (hMV : ∀ x, Mm *ᵥ V x = V (Map.rotCLM μ x)) (hWM : ∀ e, W (Mm *ᵥ e) = Map.rotCLM μ (W e))
    (hWV : ∀ x, W (V x) = x) {Lm : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ e, Lm *ᵥ e = Mm *ᵥ e - V (Map.rotCLM μ (W e))) (hS : LTI.SchurStable Lm)
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖F (p + e) - p - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 N, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (N + 1))
    {φ : ℝ² → (Fin n → ℝ)} (hφ : HasStrictFDerivAt φ (0 : ℝ² →L[ℝ] (Fin n → ℝ)) 0)
    (hφ0 : φ 0 = 0) (hWφ : ∀ x, W (φ x) = 0)
    (hD : (fun x : ℝ² => jetPoly Mm Pj N (V x + φ x) - V (W (jetPoly Mm Pj N (V x + φ x))) -
      φ (W (jetPoly Mm Pj N (V x + φ x)))) =O[𝓝 0] fun x => ‖x‖ ^ N)
    {Pf : MvPolynomial (Fin 2) ℂ} (hPf : OrdGE 2 (Pf - MvPolynomial.C μ * MvPolynomial.X 0))
    (hs : (fun x : ℝ² => Map.cplx (W (jetPoly Mm Pj N (V x + φ x))) - ev Pf (Map.cplx x))
      =O[𝓝 0] fun x => ‖x‖ ^ (N + 1)) :
    ∃ y : ℝ² → (Fin n → ℝ),
      (fun x : ℝ² => y x - φ x) =O[𝓝 0] (fun x => ‖x‖ ^ N) ∧ (∀ x, W (y x) = 0) ∧
      (∃ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ),
        OrdGE 2 (U - MvPolynomial.X 0) ∧ a 0 = μ ∧ (∀ k, N ≤ 2 * k → a k = 0) ∧
        (fun z => ev U (ev Pf z) - ev (nfPoly a N) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1))) ∧
      ∀ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ) (K : ℕ), OrdGE 2 (U - MvPolynomial.X 0) →
        a 0 = μ →
        (fun z => ev U (ev Pf z) - ev (nfPoly a K) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1)) →
      ∀ j : ℕ, 1 ≤ j → 2 * j + 1 ≤ N → (∀ i, 1 ≤ i → i < j → radialCoeff a K i = 0) →
        radialCoeff a K j < 0 → ∃ δ > 0,
          (∀ x : ℝ², x ≠ 0 → ‖x‖ < δ →
            (∀ k, F^[k] (p + (V x + y x)) - p = V (W (F^[k] (p + (V x + y x)) - p)) +
              y (W (F^[k] (p + (V x + y x)) - p))) ∧
            Tendsto (fun k : ℕ => (k : ℝ) * ‖W (F^[k] (p + (V x + y x)) - p)‖ ^ (2 * j))
              atTop (𝓝 (1 / (j * -radialCoeff a K j)))) ∧
          (∀ ε > 0, ∃ η > 0, ∀ e : Fin n → ℝ, ‖e‖ < η → ∀ k, ‖F^[k] (p + e) - p‖ < ε) ∧
          (∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∀ e : Fin n → ℝ, ‖e‖ < δ → ∀ k,
            ‖F^[k] (p + e) - p - (V (W (F^[k] (p + e) - p)) + y (W (F^[k] (p + e) - p)))‖ ≤
              C * ϑ ^ k * ‖e‖) ∧
          ∀ e : Fin n → ℝ, ‖e‖ < δ →
            (∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧ ∀ k, ‖F^[k] (p + e) - p‖ ≤ C * ϑ ^ k) ∨
            Tendsto (fun k : ℕ => (k : ℝ) * ‖W (F^[k] (p + e) - p)‖ ^ (2 * j)) atTop
              (𝓝 (1 / (j * -radialCoeff a K j))) := by
  obtain ⟨m, ρ, C', hm, hLm, hρ, hP', hPp', hTay', hMV', hWM', hWV', hφE', hφE0, hWφE, hDE,
    hsE⟩ := euclid_candidate hPp hPD hMV hWM hWV hL hS hρ₀ hTay hφ hφ0 hWφ hD hs
  obtain ⟨yE, hyE, hWyE, hNF, hv⟩ := ns_rate_of_candidate hμ hN hres hP' hPp' hMV' hWM' hWV' hm
    hLm hρ hTay' hφE' hφE0 hWφE hDE hPf hsE
  set εL : ℝⁿ →L[ℝ] (Fin n → ℝ) := (εE : ℝⁿ →L[ℝ] (Fin n → ℝ)) with hεL
  set εS : (Fin n → ℝ) →L[ℝ] ℝⁿ := ((εE).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ) with hεS
  have hWy : ∀ x, W (εE (yE x)) = 0 := fun x => hWyE x
  have hy : (fun x : ℝ² => εE (yE x) - φ x) =O[𝓝 0] fun x => ‖x‖ ^ N := by
    refine ((εL.isBigO_comp _ _).trans hyE).congr_left fun x => ?_
    show εE (yE x - (εE).symm (φ x)) = εE (yE x) - φ x
    rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]
  -- the surface and the returns read on `ℝⁿ`
  have hsurfE : ∀ x : ℝ², (εE).symm p + ((εS.comp V) x + yE x) =
      (εE).symm p + (εE).symm (V x + εE (yE x)) := fun x => by
    show _ + ((εE).symm (V x) + yE x) = _
    rw [map_add, ContinuousLinearEquiv.symm_apply_apply]
  have hit : ∀ (z : Fin n → ℝ) k, (euclidMap F)^[k] ((εE).symm p + (εE).symm z) - (εE).symm p =
      (εE).symm (F^[k] (p + z) - p) := iterate_euclidMap_sub F p
  have hW : ∀ v : Fin n → ℝ, (W.comp εL) ((εE).symm v) = W v := fun v => by
    show W (εE ((εE).symm v)) = W v
    rw [ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨fun x => εE (yE x), hy, hWy, hNF, fun U a K hU ha0 hconjP j hj hjN hρj hneg => ?_⟩
  obtain ⟨δ, hδ, hsurf, hLS, ⟨Cs, ϑs, hϑs0, hϑs1, hS⟩, hdich⟩ :=
    hv U a K hU ha0 hconjP j hj hjN hρj hneg
  have hεS1 : 0 < ‖εS‖ + 1 := by positivity
  have hεL1 : 0 < ‖εL‖ + 1 := by positivity
  have hLe : ∀ v : Fin n → ℝ, ‖v‖ ≤ ‖εL‖ * ‖(εE).symm v‖ := fun v => by
    have := εL.le_opNorm ((εE).symm v)
    rwa [show εL ((εE).symm v) = v from ContinuousLinearEquiv.apply_symm_apply _ _] at this
  have hsm : ∀ η > 0, ∀ e : Fin n → ℝ, ‖e‖ < η / (‖εS‖ + 1) → ‖(εE).symm e‖ < η :=
    fun η _ e he => by
      have h1 : ‖(εE).symm e‖ ≤ ‖εS‖ * ‖e‖ := εS.le_opNorm e
      rw [lt_div_iff₀ hεS1] at he
      nlinarith [norm_nonneg e, norm_nonneg εS]
  refine ⟨min δ (δ / (‖εS‖ + 1)), lt_min hδ (div_pos hδ hεS1), fun x hx0 hx => ?_,
    fun ε hε => ?_, ⟨‖εL‖ * |Cs| * ‖εS‖, ϑs, hϑs0, hϑs1, fun e he k => ?_⟩, fun e he => ?_⟩
  · obtain ⟨h1, h2⟩ := hsurf x hx0 (hx.trans_le (min_le_left _ _))
    have hw : ∀ k, (W.comp εL) ((euclidMap F)^[k] ((εE).symm p + ((εS.comp V) x + yE x)) -
        (εE).symm p) = W (F^[k] (p + (V x + εE (yE x))) - p) := fun k => by
      rw [hsurfE, hit, hW]
    refine ⟨fun k => ?_, h2.congr fun k => by rw [hw k]⟩
    have h := h1 k
    rw [hw k, hsurfE, hit] at h
    have h' := congrArg εE h
    rw [ContinuousLinearEquiv.apply_symm_apply] at h'
    beta_reduce
    conv_lhs => rw [h']
    show εE ((εE).symm (V (W (F^[k] (p + (V x + εE (yE x))) - p))) +
      yE (W (F^[k] (p + (V x + εE (yE x))) - p))) = _
    rw [map_add, ContinuousLinearEquiv.apply_symm_apply]
  · -- Lyapunov stability, read on `Fin n → ℝ`
    obtain ⟨η, hη, hst⟩ := hLS (ε / (‖εL‖ + 1)) (div_pos hε hεL1)
    refine ⟨η / (‖εS‖ + 1), div_pos hη hεS1, fun e he k => ?_⟩
    have h := hst ((εE).symm p + (εE).symm e) (by rw [add_sub_cancel_left]; exact hsm η hη e he) k
    rw [hit] at h
    calc ‖F^[k] (p + e) - p‖ ≤ ‖εL‖ * ‖(εE).symm (F^[k] (p + e) - p)‖ := hLe _
      _ ≤ ‖εL‖ * (ε / (‖εL‖ + 1)) := mul_le_mul_of_nonneg_left h.le (norm_nonneg _)
      _ < ε := by
          rw [← mul_div_assoc, div_lt_iff₀ hεL1]; nlinarith [norm_nonneg εL]
  · -- the geometric attraction to the surface, read on `Fin n → ℝ`
    have h := hS _ (hsm δ hδ e (he.trans_le (min_le_right _ _))) k
    rw [hit, hW] at h
    have e1 : (εE).symm (F^[k] (p + e) - p) - ((εS.comp V) (W (F^[k] (p + e) - p)) +
        yE (W (F^[k] (p + e) - p))) = (εE).symm (F^[k] (p + e) - p -
          (V (W (F^[k] (p + e) - p)) + εE (yE (W (F^[k] (p + e) - p))))) := by
      rw [map_sub (εE).symm (F^[k] (p + e) - p), map_add (εE).symm,
        ContinuousLinearEquiv.symm_apply_apply]
      rfl
    rw [e1] at h
    show ‖F^[k] (p + e) - p - (V (W (F^[k] (p + e) - p)) + εE (yE (W (F^[k] (p + e) - p))))‖ ≤ _
    calc _ ≤ ‖εL‖ * ‖(εE).symm (F^[k] (p + e) - p -
          (V (W (F^[k] (p + e) - p)) + εE (yE (W (F^[k] (p + e) - p)))))‖ := hLe _
      _ ≤ ‖εL‖ * (|Cs| * ϑs ^ k * (‖εS‖ * ‖e‖)) := by
          refine mul_le_mul_of_nonneg_left (h.trans ?_) (norm_nonneg _)
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self Cs)
            (pow_nonneg hϑs0 k)) (norm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (εS.le_opNorm e) (by positivity))
      _ = ‖εL‖ * |Cs| * ‖εS‖ * ϑs ^ k * ‖e‖ := by ring
  · have heE : ‖(εE).symm e‖ < δ := by
      have h1 : ‖(εE).symm e‖ ≤ ‖εS‖ * ‖e‖ := εS.le_opNorm e
      have h2 : ‖e‖ < δ / (‖εS‖ + 1) := he.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ hεS1] at h2
      nlinarith [norm_nonneg e, norm_nonneg εS]
    have hcoord : ∀ k, (euclidMap F)^[k] ((εE).symm p + (εE).symm e) - (εE).symm p =
        (εE).symm (F^[k] (p + e) - p) := hit e
    rcases hdich _ heE with ⟨C₁, ϑ, hϑ0, hϑ1, hb⟩ | ht
    · left
      refine ⟨‖εL‖ * C₁, ϑ, hϑ0, hϑ1, fun k => ?_⟩
      have h1 := hb k
      rw [hcoord] at h1
      have h2 : ‖F^[k] (p + e) - p‖ ≤ ‖εL‖ * ‖(εE).symm (F^[k] (p + e) - p)‖ := by
        have := εL.le_opNorm ((εE).symm (F^[k] (p + e) - p))
        rwa [show εL ((εE).symm (F^[k] (p + e) - p)) = F^[k] (p + e) - p from
          ContinuousLinearEquiv.apply_symm_apply _ _] at this
      calc ‖F^[k] (p + e) - p‖ ≤ ‖εL‖ * (C₁ * ϑ ^ k) :=
            h2.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
        _ = ‖εL‖ * C₁ * ϑ ^ k := by ring
    · right
      refine ht.congr fun k => ?_
      rw [hcoord, hW]

/-- **The escape time along a periodic orbit, at the Poincaré map.** Under the hypotheses of
`ns_rate_of_jet` on a map `F` of `Fin n → ℝ` (the Poincaré map `Π` of a periodic orbit), `Pf`
has a normal form, and an invariant surface `x ↦ p + V x + y(x)` (`y = φ + O(‖x‖^N)`,
`W ∘ y = 0`) satisfies, for every normal form `U, a, K` of `Pf` supplied by the caller, at every
first positive radial coefficient `ρ_j > 0` (`2j + 1 ≤ N`) and
for every `0 < ε < 1`: there is `r₀ > 0` such that for every radius `0 < s ≤ r₀` and every
`0 < ‖x‖ < s` the centre coordinate `w_i = W(Fⁱ(p + V x + y x) − p)` of the returns leaves the
punctured disc `0 < ‖w‖ < s`; at every exit time `T` the returns stayed on the surface
(`i ≤ T`) and `V(x)^{−j} − (4/s²)^j ≤ (1 + ε) j ρ_j T`, `(1 − ε) j ρ_j (T − 1) ≤ V(x)^{−j}`
(`V = NeimarkSackerRate.nfSq U`; `ns_escape_of_candidate` for `FlipOrbit.euclidMap F`,
`NeimarkSackerHigherReduction.euclid_candidate`). The surface contains the small full backward
orbits: there is `ρ > 0` such that every `q` with `Fᵏ(p + e) = q` for orbit segments in the ball
of radius `ρ` about `p` of every length `k` lies on it, `q − p = V(W(q − p)) + y(W(q − p))`; for
`nsField` (`c > 0`) this makes it the invariant plane near `p`
(`NeimarkSackerCyclesRate.nsField_rate`). -/
@[tmio T, powerlib_foundation] theorem ns_escape_of_jet {F : (Fin n → ℝ) → Fin n → ℝ}
    {p : Fin n → ℝ} {Mm : Matrix (Fin n) (Fin n) ℝ} (hPp : F p = p)
    (hPD : HasStrictFDerivAt F (Matrix.toLin' Mm).toContinuousLinearMap p) {μ : ℂ}
    (hμ : ‖μ‖ = 1) {N : ℕ} (hN : 1 ≤ N) (hres : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → μ ^ m ≠ 1)
    {V : ℝ² →L[ℝ] (Fin n → ℝ)} {W : (Fin n → ℝ) →L[ℝ] ℝ²}
    (hMV : ∀ x, Mm *ᵥ V x = V (Map.rotCLM μ x)) (hWM : ∀ e, W (Mm *ᵥ e) = Map.rotCLM μ (W e))
    (hWV : ∀ x, W (V x) = x) {Lm : Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ e, Lm *ᵥ e = Mm *ᵥ e - V (Map.rotCLM μ (W e))) (hS : LTI.SchurStable Lm)
    {Pj : FormalMultilinearSeries ℝ (Fin n → ℝ) (Fin n → ℝ)} {C ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hTay : ∀ e, ‖e‖ ≤ ρ₀ → ‖F (p + e) - p - Mm *ᵥ e -
      ∑ j ∈ Finset.Icc 2 N, Pj j (fun _ => e)‖ ≤ C * ‖e‖ ^ (N + 1))
    {φ : ℝ² → (Fin n → ℝ)} (hφ : HasStrictFDerivAt φ (0 : ℝ² →L[ℝ] (Fin n → ℝ)) 0)
    (hφ0 : φ 0 = 0) (hWφ : ∀ x, W (φ x) = 0)
    (hD : (fun x : ℝ² => jetPoly Mm Pj N (V x + φ x) - V (W (jetPoly Mm Pj N (V x + φ x))) -
      φ (W (jetPoly Mm Pj N (V x + φ x)))) =O[𝓝 0] fun x => ‖x‖ ^ N)
    {Pf : MvPolynomial (Fin 2) ℂ} (hPf : OrdGE 2 (Pf - MvPolynomial.C μ * MvPolynomial.X 0))
    (hs : (fun x : ℝ² => Map.cplx (W (jetPoly Mm Pj N (V x + φ x))) - ev Pf (Map.cplx x))
      =O[𝓝 0] fun x => ‖x‖ ^ (N + 1)) :
    ∃ y : ℝ² → (Fin n → ℝ),
      (fun x : ℝ² => y x - φ x) =O[𝓝 0] (fun x => ‖x‖ ^ N) ∧ (∀ x, W (y x) = 0) ∧
      (∃ ρ > 0, ∀ q : Fin n → ℝ,
        (∀ k, ∃ e, (∀ j < k, ‖F^[j] (p + e) - p‖ < ρ) ∧ F^[k] (p + e) = q) →
        q - p = V (W (q - p)) + y (W (q - p))) ∧
      (∃ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ),
        OrdGE 2 (U - MvPolynomial.X 0) ∧ a 0 = μ ∧ (∀ k, N ≤ 2 * k → a k = 0) ∧
        (fun z => ev U (ev Pf z) - ev (nfPoly a N) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1))) ∧
      ∀ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ) (K : ℕ), OrdGE 2 (U - MvPolynomial.X 0) →
        a 0 = μ →
        (fun z => ev U (ev Pf z) - ev (nfPoly a K) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1)) →
      ∀ j : ℕ, 1 ≤ j → 2 * j + 1 ≤ N → (∀ i, 1 ≤ i → i < j → radialCoeff a K i = 0) →
        0 < radialCoeff a K j → ∀ ε : ℝ, 0 < ε → ε < 1 →
        ∃ r₀ > 0, ∀ s, 0 < s → s ≤ r₀ → ∀ x : ℝ², x ≠ 0 → ‖x‖ < s →
          (∃ T : ℕ, (∀ i < T, W (F^[i] (p + (V x + y x)) - p) ≠ 0 ∧
              ‖W (F^[i] (p + (V x + y x)) - p)‖ < s) ∧
            ¬ (W (F^[T] (p + (V x + y x)) - p) ≠ 0 ∧ ‖W (F^[T] (p + (V x + y x)) - p)‖ < s)) ∧
          ∀ T : ℕ, (∀ i < T, W (F^[i] (p + (V x + y x)) - p) ≠ 0 ∧
              ‖W (F^[i] (p + (V x + y x)) - p)‖ < s) →
            ¬ (W (F^[T] (p + (V x + y x)) - p) ≠ 0 ∧ ‖W (F^[T] (p + (V x + y x)) - p)‖ < s) →
            (∀ i ≤ T, F^[i] (p + (V x + y x)) - p = V (W (F^[i] (p + (V x + y x)) - p)) +
              y (W (F^[i] (p + (V x + y x)) - p))) ∧
            (nfSq U x ^ j)⁻¹ - (4 / s ^ 2) ^ j ≤ (1 + ε) * (j * radialCoeff a K j) * T ∧
            (1 - ε) * (j * radialCoeff a K j) * (T - 1) ≤ (nfSq U x ^ j)⁻¹ := by
  obtain ⟨m, ρ, C', hm, hLm, hρ, hP', hPp', hTay', hMV', hWM', hWV', hφE', hφE0, hWφE, hDE,
    hsE⟩ := euclid_candidate hPp hPD hMV hWM hWV hL hS hρ₀ hTay hφ hφ0 hWφ hD hs
  obtain ⟨yE, hyE, hWyE, ⟨ρE, hρE, hback⟩, hNF, hv⟩ := ns_escape_of_candidate hμ hN hres hP'
    hPp' hMV' hWM' hWV' hm hLm hρ hTay' hφE' hφE0 hWφE hDE hPf hsE
  set εL : ℝⁿ →L[ℝ] (Fin n → ℝ) := (εE : ℝⁿ →L[ℝ] (Fin n → ℝ)) with hεL
  set εS : (Fin n → ℝ) →L[ℝ] ℝⁿ := ((εE).symm : (Fin n → ℝ) →L[ℝ] ℝⁿ) with hεS
  have hWy : ∀ x, W (εE (yE x)) = 0 := fun x => hWyE x
  have hy : (fun x : ℝ² => εE (yE x) - φ x) =O[𝓝 0] fun x => ‖x‖ ^ N := by
    refine ((εL.isBigO_comp _ _).trans hyE).congr_left fun x => ?_
    show εE (yE x - (εE).symm (φ x)) = εE (yE x) - φ x
    rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]
  have hsurfE : ∀ x : ℝ², (εE).symm p + ((εS.comp V) x + yE x) =
      (εE).symm p + (εE).symm (V x + εE (yE x)) := fun x => by
    show _ + ((εE).symm (V x) + yE x) = _
    rw [map_add, ContinuousLinearEquiv.symm_apply_apply]
  have hit : ∀ (z : Fin n → ℝ) k, (euclidMap F)^[k] ((εE).symm p + (εE).symm z) - (εE).symm p =
      (εE).symm (F^[k] (p + z) - p) := iterate_euclidMap_sub F p
  have hW : ∀ v : Fin n → ℝ, (W.comp εL) ((εE).symm v) = W v := fun v => by
    show W (εE ((εE).symm v)) = W v
    rw [ContinuousLinearEquiv.apply_symm_apply]
  -- the small full backward orbits lie on the surface, read in the coordinates `Fin n → ℝ`
  have hS1 : 0 < ‖εS‖ + 1 := by positivity
  have hsurf : ∀ q : Fin n → ℝ, (∀ k, ∃ e, (∀ j < k, ‖F^[j] (p + e) - p‖ < ρE / (‖εS‖ + 1)) ∧
      F^[k] (p + e) = q) → q - p = V (W (q - p)) + εE (yE (W (q - p))) := by
    intro q hq
    have h := hback ((εE).symm q) fun k => by
      obtain ⟨e, he, hk⟩ := hq k
      refine ⟨(εE).symm e, fun j hj => ?_, ?_⟩
      · rw [hit e j]
        calc ‖(εE).symm (F^[j] (p + e) - p)‖ ≤ ‖εS‖ * ‖F^[j] (p + e) - p‖ := εS.le_opNorm _
          _ ≤ ‖εS‖ * (ρE / (‖εS‖ + 1)) := by
              gcongr; exact (he j hj).le
          _ < ρE := by
              rw [mul_div_assoc', div_lt_iff₀ hS1]; nlinarith
      · have h1 := hit e k
        rw [hk, map_sub] at h1
        exact sub_left_inj.mp h1
    rw [← map_sub, hW] at h
    have h' := congrArg εE h
    simpa only [hεS, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_add,
      ContinuousLinearEquiv.apply_symm_apply] using h'
  refine ⟨fun x => εE (yE x), hy, hWy, ⟨ρE / (‖εS‖ + 1), div_pos hρE hS1, hsurf⟩, hNF,
    fun U a K hU ha0 hconjP j hj hjN hρj hpos ε hε hε1 => ?_⟩
  obtain ⟨r₀, hr₀, hesc⟩ := hv U a K hU ha0 hconjP j hj hjN hρj hpos ε hε hε1
  refine ⟨r₀, hr₀, fun s hs hsr x hx0 hxs => ?_⟩
  obtain ⟨hex, hbd⟩ := hesc s hs hsr x hx0 hxs
  have hw : ∀ k, (W.comp εL) ((euclidMap F)^[k] ((εE).symm p + ((εS.comp V) x + yE x)) -
      (εE).symm p) = W (F^[k] (p + (V x + εE (yE x))) - p) := fun k => by
    rw [hsurfE, hit, hW]
  simp only [hw] at hex hbd
  refine ⟨hex, fun T hT hTn => ?_⟩
  obtain ⟨h1, b1, b2⟩ := hbd T hT hTn
  refine ⟨fun i hi => ?_, b1, b2⟩
  have h := h1 i hi
  rw [hsurfE, hit] at h
  have h' := congrArg εE h
  rw [ContinuousLinearEquiv.apply_symm_apply] at h'
  beta_reduce
  conv_lhs => rw [h']
  show εE ((εE).symm (V (W (F^[i] (p + (V x + εE (yE x))) - p))) +
    yE (W (F^[i] (p + (V x + εE (yE x))) - p))) = _
  rw [map_add, ContinuousLinearEquiv.apply_symm_apply]

end OrbitLevel

end powerlib.Periodic.NeimarkSackerRateReduction
