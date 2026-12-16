import theorem.Periodic.NeimarkSackerCyclesReturnMap
import theorem.Periodic.NeimarkSackerRateReduction
import theorem.Periodic.ReturnRate

/-! # The rate and the escape time at the cycles of `nsField`

`theorem/Periodic/NeimarkSackerCyclesReturnMap.lean` (`nsField_poincareMap`) gives the smooth
Poincaré map `Π` of the flow `nsField ω c p` (cut off outside the ball of radius `6`) at the cycle
point `p₀ = (1, 0, 0, 0)` on the section `{ξ₁ = 0}`, with its jet and the expansion
`Z₂(Π ξ) = μ (w + 2πc |w|^{2p} w) + O(|w|^{2p+3})`, `μ = e^{2πiω}`.
`theorem/Periodic/NeimarkSackerRateReduction.lean` (`ns_rate_of_jet`, `ns_escape_of_jet`) proves
the algebraic rate and the escape time at the Poincaré map of a periodic orbit under explicit
hypotheses (splitting, deflation, candidate surface, planar expansion), for every normal form of
the planar expansion supplied by the caller. This module discharges them for every `p ≥ 1`:

* **The Jacobian** (`nsSectionMatrix_eq`): the monodromy of the cut-off field along the cycle is
  that of `nsField` (`LocalField.fderiv_localField_eq` on the cycle, `monodromy_nsField`), and
  the section matrix is `diag(e^{−4π}, 0) ⊕ R(2πω)`; the splitting is the `z₂`-plane
  (`nsV`, `nsW`), the deflated matrix `diag(e^{−4π}, 0, 0, 0)` is Schur stable.
* **The candidate is the invariant plane** `z₁ = (1, 0)`: a solution from `p₀ + V x` is
  `(unitCycle t, z₂(t))` (`isIntegralCurveOn_join`), so `Π(p₀ + V x) = p₀ + V(W(Π(p₀ + V x)))`;
  the jet of order `N = 2p + 1` of `Π` agrees with `Π` up to `O(‖x‖^{N+1})` on the plane, so the
  candidate `φ = 0` has the defect `O(‖x‖^{N+1})` and the planar expansion is
  `μ z (1 + 2πc |z|^{2p})` up to `O(|z|^{N+1})` — no closed form of `PoincareMapJet.poincareJet`
  is needed.
* **The normal form is the expansion itself**: `μ z (1 + 2πc |z|^{2p}) = nfPoly a N` with
  `a₀ = μ`, `a_p = 2πc μ`, `aₖ = 0` otherwise (`nsCoeffs`, `ev_nsCoeffs`), so `U = z` is a normal
  form, supplied to `ns_rate_of_jet`; its radial coefficients are `ρ₁ = … = ρ_{p−1} = 0`,
  `ρ_p = 2 Re(μ̄ a_p) = 4πc` (`radialCoeff_nsCoeffs`); for `p = 1`, `ℓ₁ = ρ₁/2 = 2πc`.
* **The verdicts** (`nsField_rate`): under `μᵐ ≠ 1` (`1 ≤ m ≤ 2p + 2`), for `c < 0` the returns
  obey `k ‖W(Πᵏ ξ − p₀)‖^{2p} → 1/(4πp|c|)` on a surface through `p₀` and every return sequence
  near `p₀` either converges geometrically or has this rate; for `c > 0` the transverse
  coordinate leaves every small disc, with the exit time `T ≈ 1/(4πpc |w₀|^{2p})`.
* **The plane and continuous time** (`nsField_rate`, last conjunct, `c < 0`): the planar return
  map `w ↦ W(Π(p₀ + V w) − p₀)` has the normal form `U = z` directly, so the returns from the
  invariant plane itself have the rate; the return time is `2π` there
  (`nsField_poincareMap`), so the returns are the flow at `2πk`, and the full deviation
  `‖Πᵏ − p₀‖ ≍ ‖W(Πᵏ − p₀)‖` goes through `ReturnRate.rate_between_returns`:
  `s ‖X(s) − x_*(s − 2πk)‖^{2p} ≍ 1` between the returns.

Scope.
* The discrete rate is that of the returns to the section, in the transverse coordinate
  `W = (ξ₂, ξ₃)`; the surface `y` of the general clauses is the one built by
  `NeimarkSackerJetCandidate` (`y = O(‖x‖^{2p+1})`); the invariant plane itself is treated in the
  last clause (`c < 0`, starts on the plane). Continuous time gives two-sided bounds only (the
  factors `e^{±2pK·2π}` of `ReturnRate` are lost), not the limit of `s ‖X(s) − x_*‖^{2p}`; the
  escape time (`c > 0`) is not converted to continuous time.
* The invariance of the first nonvanishing radial coefficient across normal forms
  (`Map.NeimarkSackerEscape.radialCoeff_unique`) is not used: the theorems of
  `NeimarkSackerRateReduction` take the normal form from the caller, here `U = z`.
* Generic mathematics; no model family.

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §4.7, §5.4; the open item
of `theorem/Periodic/NeimarkSackerCyclesReturnMap.lean` (Scope: "the verdict and rate theorems
(`NeimarkSackerRateReduction.ns_rate_of_jet`) are not instantiated for it"); wave-14 briefs H5c,
item 1 (`p = 1`), and H5d, items 1 (`p ≥ 2`) and 2 (continuous time).

Results.
* `nsV`, `nsW`, `nsSectionMatrix`, `nsDeflated`, `nsCoeffs`.
* `nsV_apply`, `cplx_nsW`, `exp_two_pi_mul_I`, `nsSectionMatrix_nsV`, `nsW_nsSectionMatrix`,
  `nsW_nsV`, `nsDeflated_mulVec`, `schurStable_nsDeflated`, `nsCoeffs_zero`, `ev_nsCoeffs`,
  `radPoly_two_terms`, `radialCoeff_nsCoeffs` (private).
* **`nsSectionMatrix_eq`** — the Jacobian of the Poincaré map of the cut-off field.
* **`nsField_rate`** — the rate (`c < 0`) and the escape time (`c > 0`) of the returns; the rate
  on the invariant plane and between the returns, in continuous time (`c < 0`).

Corrections.
None.

Family and connection conclusions.
None: static evidence on autonomous ODEs and their return maps.
-/

noncomputable section
namespace powerlib.Periodic.NeimarkSackerCyclesRate

open Set Function Filter Topology Asymptotics ComplexConjugate MvPolynomial CriticalCycles
  NeimarkSackerCycles NeimarkSackerCyclesReturn NeimarkSackerCyclesReturnMap Transform
  FlowDerivative PoincareSection PoincareMapJet NeimarkSackerHigherReduction
  NeimarkSackerRateReduction Map.NeimarkSackerHigher Map.NeimarkSackerRate
open scoped Matrix

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The transverse plane `z₂` of `ℝ⁴`: `x ↦ (0, 0, x₀, x₁)`. -/
def nsV : ℝ² →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi ![0, 0, EuclideanSpace.proj 0, EuclideanSpace.proj 1]

/-- The transverse coordinate `ξ ↦ (ξ₂, ξ₃)` of `ℝ⁴`. -/
def nsW : (Fin 4 → ℝ) →L[ℝ] ℝ² :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] ℝ²).comp pr2

/-- The Jacobian `diag(e^{−4π}, 0) ⊕ R(2πω)` of the Poincaré map of `nsField ω c p` at the
cycle point `(1, 0, 0, 0)`. -/
def nsSectionMatrix (ω : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.exp (-(4 * Real.pi)), 0, 0, 0; 0, 0, 0, 0;
    0, 0, Real.cos (2 * Real.pi * ω), -Real.sin (2 * Real.pi * ω);
    0, 0, Real.sin (2 * Real.pi * ω), Real.cos (2 * Real.pi * ω)]

/-- The Jacobian with the critical pair deflated, `diag(e^{−4π}, 0, 0, 0)`. -/
def nsDeflated : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.exp (-(4 * Real.pi)), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

@[tmio T, powerlib_foundation] private theorem nsV_apply (x : ℝ²) :
    nsV x = ![0, 0, x 0, x 1] := by
  funext i; fin_cases i <;> simp [nsV]

@[tmio T, powerlib_foundation] private theorem cplx_nsW (e : Fin 4 → ℝ) :
    Map.cplx (nsW e) = toComplex (pr2 e) := by
  apply Complex.ext <;> simp [nsW, Map.cplx, toComplex]

/-- **The Jacobian of the Poincaré map of the cut-off field** at `(1, 0, 0, 0)`: the cut-off does
not change the field near the cycle, so the monodromy is `fundMat ω (2π)`, and the section matrix
along `f(p₀) = (0, 1, 0, 0)` is `nsSectionMatrix ω`. -/
@[tmio T, powerlib_foundation] theorem nsSectionMatrix_eq (ω c : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    sectionMatrix (monodromy (variationalMatrix
          (LocalField.localField (fun _ => nsField ω c p) 6 0) nsCycle) (2 * Real.pi) 0)
          (LocalField.localField (fun _ => nsField ω c p) 6 0 (nsCycle 0)) =
      nsSectionMatrix ω := by
  have hcyc : ∀ t, ‖nsCycle t‖ < 6 := fun t => by
    rw [nsCycle]
    refine (norm_join_le _ _).trans_lt ?_
    rw [norm_zero, add_zero]
    linarith [norm_unitCycle_le t]
  have hvar : variationalMatrix (LocalField.localField (fun _ => nsField ω c p) 6 0) nsCycle =
      variationalMatrix (nsField ω c p) nsCycle := funext fun t => by
    rw [variationalMatrix, variationalMatrix, LocalField.fderiv_localField_eq (hcyc t)]
  have hp0 : nsCycle 0 = ![1, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [nsCycle, NeimarkSackerCycles.join, unitCycle]
  have hf0 : LocalField.localField (fun _ => nsField ω c p) 6 0 (nsCycle 0) =
      ![0, 1, 0, 0] := by
    rw [LocalField.localField_eq (hcyc 0).le, hp0]
    funext i
    fin_cases i <;> simp [nsField, NeimarkSackerCycles.join, planarField, sqr, Transform.J,
      dotProduct, Fin.sum_univ_two]
  rw [hvar, monodromy_nsField hp, fundMat_two_pi, hf0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nsSectionMatrix, sectionMatrix, Matrix.vecMulVec, dotProduct, Fin.sum_univ_four]

@[tmio T, powerlib_foundation] private theorem exp_two_pi_mul_I (ω : ℝ) :
    Complex.exp (2 * Real.pi * ω * Complex.I) =
      ⟨Real.cos (2 * Real.pi * ω), Real.sin (2 * Real.pi * ω)⟩ := by
  apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, mul_comm, mul_left_comm]

@[tmio T, powerlib_foundation] private theorem nsSectionMatrix_nsV (ω : ℝ) (x : ℝ²) :
    nsSectionMatrix ω *ᵥ nsV x =
      nsV (Map.rotCLM (Complex.exp (2 * Real.pi * ω * Complex.I)) x) := by
  rw [exp_two_pi_mul_I]
  funext i
  fin_cases i <;>
    simp [nsSectionMatrix, nsV, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Map.rotCLM_apply,
      Map.ofCplx, Map.cplx] <;> ring

@[tmio T, powerlib_foundation] private theorem nsW_nsSectionMatrix (ω : ℝ) (e : Fin 4 → ℝ) :
    nsW (nsSectionMatrix ω *ᵥ e) =
      Map.rotCLM (Complex.exp (2 * Real.pi * ω * Complex.I)) (nsW e) := by
  rw [exp_two_pi_mul_I]
  ext i
  fin_cases i <;>
    simp [nsSectionMatrix, nsW, dotProduct, Fin.sum_univ_four, Map.rotCLM_apply, Map.ofCplx,
      Map.cplx] <;> ring

@[tmio T, powerlib_foundation] private theorem nsW_nsV (x : ℝ²) : nsW (nsV x) = x := by
  ext i; fin_cases i <;> simp [nsW, nsV]

@[tmio T, powerlib_foundation] private theorem nsDeflated_mulVec (ω : ℝ) (e : Fin 4 → ℝ) :
    nsDeflated *ᵥ e = nsSectionMatrix ω *ᵥ e -
      nsV (Map.rotCLM (Complex.exp (2 * Real.pi * ω * Complex.I)) (nsW e)) := by
  rw [exp_two_pi_mul_I]
  funext i
  fin_cases i
  all_goals
    simp [nsSectionMatrix, nsDeflated, nsV, nsW, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Map.rotCLM_apply, Map.ofCplx, Map.cplx]
  ring

@[tmio T, powerlib_foundation] private theorem schurStable_nsDeflated :
    LTI.SchurStable nsDeflated := by
  intro μ v hv hμ
  have h0 := congrFun hμ 0
  have h1 := congrFun hμ 1
  have h2 := congrFun hμ 2
  have h3 := congrFun hμ 3
  simp [nsDeflated, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 h1 h2 h3
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simp
  have hv1 := (h1.resolve_left hμ0)
  have hv2 := (h2.resolve_left hμ0)
  have hv3 := (h3.resolve_left hμ0)
  have hv0 : v 0 ≠ 0 := fun h => hv (by funext i; fin_cases i <;> simp [h, hv1, hv2, hv3])
  have hμe : μ = (Real.exp (-(4 * Real.pi)) : ℂ) := by
    rw [(h0.resolve_right hv0).symm]; push_cast; rfl
  rw [hμe, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.exp_lt_one_iff]
  linarith [Real.pi_pos]

/-- The resonant coefficients of the return map of `nsField ω c p`: `a₀ = μ`, `a_p = 2πc μ` and
`aₖ = 0` otherwise (`μ = e^{2πiω}`); `nfPoly (nsCoeffs ω c p) K` is the planar expansion
`w ↦ μ w (1 + 2πc |w|^{2p})` (`p ≤ K`). -/
def nsCoeffs (ω c : ℝ) (p k : ℕ) : ℂ :=
  (if k = 0 then Complex.exp (2 * Real.pi * ω * Complex.I) else 0) +
    if k = p then 2 * Real.pi * c * Complex.exp (2 * Real.pi * ω * Complex.I) else 0

@[tmio T, powerlib_foundation] private theorem nsCoeffs_zero (ω c : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    nsCoeffs ω c p 0 = Complex.exp (2 * Real.pi * ω * Complex.I) := by
  simp [nsCoeffs, show (0 : ℕ) ≠ p by omega]

@[tmio T, powerlib_foundation] private theorem ev_nsCoeffs (ω c : ℝ) {p : ℕ} (hp : 1 ≤ p)
    (w : ℂ) : ev (nfPoly (nsCoeffs ω c p) (2 * p + 1)) w = Complex.exp (2 * Real.pi * ω *
      Complex.I) * (w + ((2 * Real.pi * c * ‖w‖ ^ (2 * p) : ℝ) : ℂ) * w) := by
  rw [ev_nfPoly, nfRadial]
  simp only [nsCoeffs, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_range]
  rw [ite_eq_left (by omega), ite_eq_left (by omega), pow_zero, mul_one, pow_mul]
  push_cast
  ring

/-- `radPoly` of a sequence with two nonzero terms. -/
@[tmio T, powerlib_foundation] private theorem radPoly_two_terms {p K : ℕ} (hpK : p ≤ K)
    (u v : ℂ) : radPoly (fun k => (if k = 0 then u else 0) + if k = p then v else 0) K =
      Polynomial.C u + Polynomial.C v * Polynomial.X ^ p := by
  ext i
  rw [coeff_radPoly, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow]
  split_ifs <;> first | rfl | simp_all

/-- **The radial coefficients of the return map of `nsField ω c p`**: `ρᵢ = 0` for `1 ≤ i < p`
and `ρ_p = 4πc`. -/
@[tmio T, powerlib_foundation] private theorem radialCoeff_nsCoeffs (ω c : ℝ) {p : ℕ}
    (hp : 1 ≤ p) {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p) :
    radialCoeff (nsCoeffs ω c p) (2 * p + 1) i = if i = p then 4 * Real.pi * c else 0 := by
  set μ := Complex.exp (2 * Real.pi * ω * Complex.I) with hμdef
  have hμ : conj μ * μ = 1 := by
    rw [Complex.conj_mul', hμdef, exp_two_pi_mul_I, Complex.norm_def, Complex.normSq_mk, ← sq,
      ← sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]
    norm_num
  have hn : nsCoeffs ω c p =
      fun k => (if k = 0 then μ else 0) + if k = p then 2 * Real.pi * c * μ else 0 :=
    funext fun k => by simp only [nsCoeffs, ← hμdef]
  have hc : (fun k => conj (nsCoeffs ω c p k)) =
      fun k => (if k = 0 then conj μ else 0) + if k = p then conj (2 * Real.pi * c * μ) else 0 :=
    funext fun k => by simp only [hn, map_add, apply_ite conj, map_zero]
  have hX : (Polynomial.X : Polynomial ℂ) ^ (2 * p) = Polynomial.X ^ p * Polynomial.X ^ p := by
    ring
  rw [radialCoeff, hc, hn, radPoly_two_terms (by omega), radPoly_two_terms (by omega)]
  have e : (Polynomial.C μ + Polynomial.C (2 * Real.pi * c * μ) * Polynomial.X ^ p) *
      (Polynomial.C (conj μ) + Polynomial.C (conj (2 * Real.pi * c * μ)) * Polynomial.X ^ p) =
      Polynomial.C (μ * conj μ) + Polynomial.C (μ * conj (2 * Real.pi * c * μ) +
        2 * Real.pi * c * μ * conj μ) * Polynomial.X ^ p +
      Polynomial.C (2 * Real.pi * c * μ * conj (2 * Real.pi * c * μ)) *
        Polynomial.X ^ (2 * p) := by
    rw [hX]; simp only [Polynomial.C_mul, Polynomial.C_add]; ring
  rw [e, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
  simp only [show i ≠ 0 by omega, show i ≠ 2 * p by omega, ite_false, zero_add, add_zero]
  split_ifs with h
  · have e2 : μ * conj (2 * Real.pi * c * μ) + 2 * Real.pi * c * μ * conj μ =
        ((4 * Real.pi * c : ℝ) : ℂ) := by
      simp only [map_mul, map_ofNat, Complex.conj_ofReal]
      push_cast
      linear_combination (4 * Real.pi * c : ℂ) * hμ
    rw [e2, Complex.ofReal_re]
  · simp

/-- **The rate and the escape time at the cycles of `nsField ω c p`**, `p ≥ 1`. Let
`μ = e^{2πiω}` with `μᵐ ≠ 1` for `1 ≤ m ≤ 2p + 2`. The cut-off field has a Poincaré map `Π`
(`nsField_poincareMap`) with `Π(p₀) = p₀`, `p₀ = (1, 0, 0, 0)`, Jacobian `nsSectionMatrix ω`,
equal near `p₀` on the section `{ξ₁ = 0}` to the time-`2π` map of `nsField`, and leaving the
plane `p₀ + V x` invariant. Its planar expansion `μ w (1 + 2πc |w|^{2p})` is already in normal
form (`U = z`, `nsCoeffs`), with `ρ₁ = … = ρ_{p−1} = 0` and `ρ_p = 4πc` (`ℓ₁ = 2πc` for `p = 1`):
* `c < 0`: there are a surface `y = O(‖x‖^{2p+1})` (`W ∘ y = 0`) and `δ > 0` such that the
  returns of `p₀ + V x + y x` (`0 < ‖x‖ < δ`) stay on it with
  `k ‖W(Πᵏ − p₀)‖^{2p} → 1/(4πp|c|)`, and every `‖e‖ < δ` has geometric convergence of
  `Πᵏ(p₀ + e)` or the same rate;
* `c > 0`: for every `0 < ε < 1` there is `r₀` such that for `0 < s ≤ r₀`, `0 < ‖x‖ < s`, the
  transverse coordinate of the returns of `p₀ + V x + y x` leaves the punctured disc of radius
  `s`, on the surface, and every exit time `T` satisfies
  `‖x‖^{−2p} − (4/s²)^p ≤ (1 + ε) 4πpc T`, `(1 − ε) 4πpc (T − 1) ≤ ‖x‖^{−2p}`;
* `c < 0`, **on the invariant plane and in continuous time**: there is `δ > 0` such that for
  `0 < ‖x‖ < δ` the returns of `p₀ + V x` stay on the plane with the same rate, and every
  solution `X` on `ℝ` of the cut-off field from `p₀ + V x` has `Πᵏ(p₀ + V x) = X(2πk)` and, for
  some `A > 0`, `B` and all large `k`, every `s ∈ [2πk, 2π(k + 1)]`:
  `A ≤ s ‖X(s) − x_*(s − 2πk)‖^{2p} ≤ B` and `s dist(X(s), x_*(ℝ))^{2p} ≤ B` (`x_* = nsCycle`;
  `ReturnRate.rate_between_returns`, the planar return map being Lyapunov stable by
  `Map.NeimarkSackerHigher.neimarkSacker_of_normalForm`). -/
@[tmio T, powerlib_foundation] theorem nsField_rate (ω c : ℝ) {p : ℕ} (hp : 1 ≤ p)
    (hres : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * p + 2 →
      Complex.exp (2 * Real.pi * ω * Complex.I) ^ m ≠ 1) :
    ∃ K : NNReal, ∃ hK : LipschitzWith K (LocalField.localField (fun _ => nsField ω c p) 6 0),
    ∃ τ : (Fin 4 → ℝ) → ℝ, ∃ r : ℝ, 0 < r ∧
      poincareMap hK τ (nsCycle 0) = nsCycle 0 ∧
      HasStrictFDerivAt (poincareMap hK τ)
        (Matrix.toLin' (nsSectionMatrix ω)).toContinuousLinearMap (nsCycle 0) ∧
      (∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r → ξ 1 = 0 →
        (∀ x : ℝ → Fin 4 → ℝ, x 0 = ξ → IsIntegralCurveOn x (fun _ => nsField ω c p) (Ici 0) →
          poincareMap hK τ ξ = x (2 * Real.pi)) ∧ poincareMap hK τ ξ 1 = 0) ∧
      (∀ x : ℝ², ‖x‖ < r → poincareMap hK τ (nsCycle 0 + nsV x) =
        nsCycle 0 + nsV (nsW (poincareMap hK τ (nsCycle 0 + nsV x)))) ∧
      (c < 0 → ∃ y : ℝ² → (Fin 4 → ℝ), y =O[𝓝 0] (fun x => ‖x‖ ^ (2 * p + 1)) ∧
        (∀ x, nsW (y x) = 0) ∧ ∃ δ > 0,
          (∀ x : ℝ², x ≠ 0 → ‖x‖ < δ →
            (∀ k, (poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + y x)) - nsCycle 0 =
              nsV (nsW ((poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + y x)) - nsCycle 0)) +
              y (nsW ((poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + y x)) - nsCycle 0))) ∧
            Tendsto (fun k : ℕ => (k : ℝ) *
              ‖nsW ((poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + y x)) - nsCycle 0)‖ ^ (2 * p))
              atTop (𝓝 (1 / (p * -(4 * Real.pi * c))))) ∧
          ∀ e : Fin 4 → ℝ, ‖e‖ < δ →
            (∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧
              ∀ k, ‖(poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0‖ ≤ C * ϑ ^ k) ∨
            Tendsto (fun k : ℕ => (k : ℝ) *
              ‖nsW ((poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0)‖ ^ (2 * p)) atTop
              (𝓝 (1 / (p * -(4 * Real.pi * c))))) ∧
      (0 < c → ∃ y : ℝ² → (Fin 4 → ℝ), y =O[𝓝 0] (fun x => ‖x‖ ^ (2 * p + 1)) ∧
        (∀ x, nsW (y x) = 0) ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ r₀ > 0, ∀ s, 0 < s → s ≤ r₀ → ∀ x : ℝ², x ≠ 0 → ‖x‖ < s →
          (∃ T : ℕ,
            (∀ i < T, nsW ((poincareMap hK τ)^[i] (nsCycle 0 + (nsV x + y x)) - nsCycle 0) ≠ 0 ∧
              ‖nsW ((poincareMap hK τ)^[i] (nsCycle 0 + (nsV x + y x)) - nsCycle 0)‖ < s) ∧
            ¬ (nsW ((poincareMap hK τ)^[T] (nsCycle 0 + (nsV x + y x)) - nsCycle 0) ≠ 0 ∧
              ‖nsW ((poincareMap hK τ)^[T] (nsCycle 0 + (nsV x + y x)) - nsCycle 0)‖ < s)) ∧
          ∀ T : ℕ,
            (∀ i < T, nsW ((poincareMap hK τ)^[i] (nsCycle 0 + (nsV x + y x)) - nsCycle 0) ≠ 0 ∧
              ‖nsW ((poincareMap hK τ)^[i] (nsCycle 0 + (nsV x + y x)) - nsCycle 0)‖ < s) →
            ¬ (nsW ((poincareMap hK τ)^[T] (nsCycle 0 + (nsV x + y x)) - nsCycle 0) ≠ 0 ∧
              ‖nsW ((poincareMap hK τ)^[T] (nsCycle 0 + (nsV x + y x)) - nsCycle 0)‖ < s) →
            (∀ i ≤ T, (poincareMap hK τ)^[i] (nsCycle 0 + (nsV x + y x)) - nsCycle 0 =
              nsV (nsW ((poincareMap hK τ)^[i] (nsCycle 0 + (nsV x + y x)) - nsCycle 0)) +
              y (nsW ((poincareMap hK τ)^[i] (nsCycle 0 + (nsV x + y x)) - nsCycle 0))) ∧
            (‖x‖ ^ (2 * p))⁻¹ - (4 / s ^ 2) ^ p ≤ (1 + ε) * (p * (4 * Real.pi * c)) * T ∧
            (1 - ε) * (p * (4 * Real.pi * c)) * (T - 1) ≤ (‖x‖ ^ (2 * p))⁻¹) ∧
      (c < 0 → ∃ δ > 0, ∀ x : ℝ², x ≠ 0 → ‖x‖ < δ →
        (∀ k, (poincareMap hK τ)^[k] (nsCycle 0 + nsV x) =
          nsCycle 0 + nsV (nsW ((poincareMap hK τ)^[k] (nsCycle 0 + nsV x) - nsCycle 0))) ∧
        Tendsto (fun k : ℕ => (k : ℝ) *
          ‖nsW ((poincareMap hK τ)^[k] (nsCycle 0 + nsV x) - nsCycle 0)‖ ^ (2 * p))
          atTop (𝓝 (1 / (p * -(4 * Real.pi * c)))) ∧
        ∀ X : ℝ → Fin 4 → ℝ,
          (∀ t, HasDerivAt X (LocalField.localField (fun _ => nsField ω c p) 6 0 (X t)) t) →
          X 0 = nsCycle 0 + nsV x →
          (∀ k : ℕ, (poincareMap hK τ)^[k] (nsCycle 0 + nsV x) = X (2 * Real.pi * k)) ∧
          ∃ A B : ℝ, 0 < A ∧ ∀ᶠ k : ℕ in atTop,
            ∀ s ∈ Icc (2 * Real.pi * k) (2 * Real.pi * (k + 1)),
              A ≤ s * ‖X s - nsCycle (s - 2 * Real.pi * k)‖ ^ (2 * p) ∧
              s * ‖X s - nsCycle (s - 2 * Real.pi * k)‖ ^ (2 * p) ≤ B ∧
              s * Metric.infDist (X s) (range nsCycle) ^ (2 * p) ≤ B) := by
  set μ := Complex.exp (2 * Real.pi * ω * Complex.I) with hμdef
  set N := 2 * p + 1 with hNdef
  obtain ⟨C, hC, hPm⟩ := nsField_poincareMap c hp (N := N) (by omega)
  obtain ⟨K, hK, τ, r, hr, hPp, hPD, ⟨C', ρ, hρ, hb⟩, hsec⟩ := hPm ω
  rw [nsSectionMatrix_eq ω c hp] at hPD hb
  set F := poincareMap hK τ with hFdef
  have hp0 : nsCycle 0 = ![1, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [nsCycle, NeimarkSackerCycles.join, unitCycle]
  have hμ : ‖μ‖ = 1 := by
    rw [hμdef, exp_two_pi_mul_I, Complex.norm_def, Complex.normSq_mk, ← sq, ← sq,
      Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hVn : ∀ x : ℝ², ‖nsV x‖ ≤ ‖x‖ := fun x => by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => ?_
    have h0 := PiLp.norm_apply_le x 0
    have h1 := PiLp.norm_apply_le x 1
    fin_cases i <;> simp [nsV_apply] <;> assumption
  set r₁ := min r (1 / 2) with hr₁
  have hr₁0 : 0 < r₁ := lt_min hr (by norm_num)
  -- the plane `z₁ = (1, 0)` is invariant
  have hplane : ∀ x : ℝ², ‖nsV x‖ < r₁ →
      F (nsCycle 0 + nsV x) = nsCycle 0 + nsV (nsW (F (nsCycle 0 + nsV x))) := by
    intro x hx
    set ξ := nsCycle 0 + nsV x with hξ
    have hξr : ‖ξ - nsCycle 0‖ < r := by
      rw [hξ, add_sub_cancel_left]; exact hx.trans_le (min_le_left _ _)
    have hξ1 : ξ 1 = 0 := by simp [hξ, hp0, nsV_apply]
    have hpr : pr2 ξ = pr2 (nsV x) := by
      funext i; fin_cases i <;> simp [hξ, hp0, nsV_apply]
    have hξ2 : sqr (pr2 ξ) < 1 := by
      have h1 := sqr_le (pr2 ξ)
      have h2 : ‖pr2 ξ‖ ≤ ‖nsV x‖ := by rw [hpr]; exact norm_pr2_le _
      have h3 : ‖nsV x‖ < 1 / 2 := hx.trans_le (min_le_right _ _)
      nlinarith [norm_nonneg (pr2 ξ)]
    obtain ⟨x', hx'0, hx', -⟩ := nsField_exists_unique ω c p hξ2
    have hu : IsIntegralCurveOn unitCycle
        (fun _ => planarField (fun _ => 1) (fun s => 1 - s)) (Ici 0) :=
      fun t _ => (hasDerivAt_unitCycle rfl (by norm_num) t).hasDerivWithinAt
    have hj := isIntegralCurveOn_join (c := c) (p := p) hu (isIntegralCurveOn_pr hx').2
    have hj0 : (fun t => join (unitCycle t) (pr2 (x' t))) 0 = ξ := by
      show join (unitCycle 0) (pr2 (x' 0)) = ξ
      rw [hx'0]
      funext i; fin_cases i <;> simp [hξ, hp0, nsV_apply, NeimarkSackerCycles.join, unitCycle]
    have hF := (hsec ξ hξr hξ1).1 _ hj0 hj
    rw [hF]
    funext i; fin_cases i <;> simp [hp0, nsV_apply, nsW, NeimarkSackerCycles.join, unitCycle]
  set Pj := poincareJet (LocalField.localField (fun _ => nsField ω c p) 6 0) nsCycle
    (2 * Real.pi) with hPj
  have hjet : ∀ e : Fin 4 → ℝ, ‖e‖ ≤ ρ →
      ‖jetPoly (nsSectionMatrix ω) Pj N e - (F (nsCycle 0 + e) - nsCycle 0)‖ ≤
        |C'| * ‖e‖ ^ (N + 1) := fun e he => by
    rw [jetPoly, norm_sub_rev]
    calc _ = ‖F (nsCycle 0 + e) - nsCycle 0 - nsSectionMatrix ω *ᵥ e -
          ∑ j ∈ Finset.Icc 2 N, Pj j (fun _ => e)‖ := by congr 1; abel
      _ ≤ C' * ‖e‖ ^ (N + 1) := hb e he
      _ ≤ |C'| * ‖e‖ ^ (N + 1) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hev : ∀ᶠ x : ℝ² in 𝓝 0, ‖x‖ < min r₁ ρ ∧ ‖x‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ²) (lt_min hr₁0 hρ),
      Metric.ball_mem_nhds (0 : ℝ²) one_pos] with x hx h1x
    rw [Metric.mem_ball, dist_zero_right] at hx h1x
    exact ⟨hx, h1x⟩
  -- on the plane, the jet is the return map up to `E = O(‖x‖^{N+1})`
  have hsplit : ∀ x : ℝ², ‖x‖ < min r₁ ρ →
      jetPoly (nsSectionMatrix ω) Pj N (nsV x) =
        (jetPoly (nsSectionMatrix ω) Pj N (nsV x) - (F (nsCycle 0 + nsV x) - nsCycle 0)) +
          nsV (nsW (F (nsCycle 0 + nsV x))) ∧
      ‖jetPoly (nsSectionMatrix ω) Pj N (nsV x) - (F (nsCycle 0 + nsV x) - nsCycle 0)‖ ≤
        |C'| * ‖x‖ ^ (N + 1) := fun x hx => by
    have hx1 : ‖nsV x‖ < r₁ := (hVn x).trans_lt (hx.trans_le (min_le_left _ _))
    have hx2 : ‖nsV x‖ ≤ ρ := ((hVn x).trans_lt (hx.trans_le (min_le_right _ _))).le
    refine ⟨?_, (hjet _ hx2).trans ?_⟩
    · have h := hplane x hx1
      rw [← add_sub_cancel_left (nsCycle 0) (nsV (nsW (F (nsCycle 0 + nsV x)))), ← h]
      abel
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hVn x) _)
        (abs_nonneg _)
  have hD : (fun x : ℝ² => jetPoly (nsSectionMatrix ω) Pj N (nsV x + (fun _ => 0) x) -
      nsV (nsW (jetPoly (nsSectionMatrix ω) Pj N (nsV x + (fun _ => 0) x))) -
      (fun _ => (0 : Fin 4 → ℝ)) (nsW (jetPoly (nsSectionMatrix ω) Pj N
        (nsV x + (fun _ => 0) x)))) =O[𝓝 0] fun x => ‖x‖ ^ N := by
    refine IsBigO.of_bound (|C'| * (1 + ‖nsV‖ * ‖nsW‖)) ?_
    filter_upwards [hev] with x hx
    simp only [add_zero, sub_zero]
    obtain ⟨h1, h2⟩ := hsplit x hx.1
    set E := jetPoly (nsSectionMatrix ω) Pj N (nsV x) - (F (nsCycle 0 + nsV x) - nsCycle 0)
    have hid : jetPoly (nsSectionMatrix ω) Pj N (nsV x) -
        nsV (nsW (jetPoly (nsSectionMatrix ω) Pj N (nsV x))) = E - nsV (nsW E) := by
      rw [h1, map_add, map_add, nsW_nsV]; abel
    rw [hid, norm_pow, norm_norm]
    have hVW : ‖nsV (nsW E)‖ ≤ ‖nsV‖ * ‖nsW‖ * ‖E‖ :=
      (nsV.le_opNorm _).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (nsW.le_opNorm _) (norm_nonneg _))
    have hx4 : ‖x‖ ^ (N + 1) ≤ ‖x‖ ^ N :=
      pow_le_pow_of_le_one (norm_nonneg _) hx.2.le (by omega)
    have hVW0 : 0 ≤ ‖nsV‖ * ‖nsW‖ := by positivity
    calc ‖E - nsV (nsW E)‖ ≤ ‖E‖ + ‖nsV‖ * ‖nsW‖ * ‖E‖ := (norm_sub_le _ _).trans (by linarith)
      _ = (1 + ‖nsV‖ * ‖nsW‖) * ‖E‖ := by ring
      _ ≤ (1 + ‖nsV‖ * ‖nsW‖) * (|C'| * ‖x‖ ^ (N + 1)) := by gcongr
      _ ≤ (1 + ‖nsV‖ * ‖nsW‖) * (|C'| * ‖x‖ ^ N) := by gcongr
      _ = |C'| * (1 + ‖nsV‖ * ‖nsW‖) * ‖x‖ ^ N := by ring
  set a := nsCoeffs ω c p with hadef
  have hs : (fun x : ℝ² => Map.cplx (nsW (jetPoly (nsSectionMatrix ω) Pj N
      (nsV x + (fun _ => 0) x))) - ev (nfPoly a N) (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ (N + 1) := by
    refine IsBigO.of_bound (‖nsW‖ * |C'| + C) ?_
    filter_upwards [hev] with x hx
    simp only [add_zero]
    obtain ⟨h1, h2⟩ := hsplit x hx.1
    set E := jetPoly (nsSectionMatrix ω) Pj N (nsV x) - (F (nsCycle 0 + nsV x) - nsCycle 0)
    set ξ := nsCycle 0 + nsV x with hξ
    have hxr : ‖x‖ < r₁ := hx.1.trans_le (min_le_left _ _)
    have hξr : ‖ξ - nsCycle 0‖ < r := by
      rw [hξ, add_sub_cancel_left]
      exact ((hVn x).trans_lt hxr).trans_le (min_le_left _ _)
    have hξ1 : ξ 1 = 0 := by simp [hξ, hp0, nsV_apply]
    have hw : toComplex (pr2 ξ) = Map.cplx x := by
      apply Complex.ext <;> simp [hξ, hp0, nsV_apply, toComplex, Map.cplx]
    have hret := (hsec ξ hξr hξ1).2.2.1
    rw [hw] at hret
    set w := Map.cplx x with hwdef
    have hwn : ‖w‖ = ‖x‖ := Map.norm_cplx x
    have hsum : Map.cplx (nsW (jetPoly (nsSectionMatrix ω) Pj N (nsV x))) -
        ev (nfPoly a N) w = Map.cplx (nsW E) + (toComplex (pr2 (F ξ)) -
          μ * (w + ((2 * Real.pi * c * ‖w‖ ^ (2 * p) : ℝ) : ℂ) * w)) := by
      rw [h1, map_add, nsW_nsV, Map.cplx_add, cplx_nsW (F ξ), hadef, ev_nsCoeffs ω c hp]
      ring
    rw [hsum, norm_pow, norm_norm]
    have hE : ‖Map.cplx (nsW E)‖ ≤ ‖nsW‖ * (|C'| * ‖x‖ ^ (N + 1)) := by
      rw [Map.norm_cplx]
      exact (nsW.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    have hx5 : ‖x‖ ^ (2 * p + 3) ≤ ‖x‖ ^ (N + 1) :=
      pow_le_pow_of_le_one (norm_nonneg _) hx.2.le (by omega)
    rw [hwn] at hret
    calc _ ≤ ‖Map.cplx (nsW E)‖ + ‖toComplex (pr2 (F ξ)) -
          μ * (w + ((2 * Real.pi * c * ‖w‖ ^ (2 * p) : ℝ) : ℂ) * w)‖ := norm_add_le _ _
      _ ≤ ‖nsW‖ * (|C'| * ‖x‖ ^ (N + 1)) + C * ‖x‖ ^ (2 * p + 3) := by
          rw [hwn]; exact add_le_add hE hret
      _ ≤ ‖nsW‖ * (|C'| * ‖x‖ ^ (N + 1)) + C * ‖x‖ ^ (N + 1) := by gcongr
      _ = (‖nsW‖ * |C'| + C) * ‖x‖ ^ (N + 1) := by ring
  have ha0 : a 0 = μ := nsCoeffs_zero ω c hp
  have hPf : OrdGE 2 (nfPoly a N - MvPolynomial.C μ * MvPolynomial.X 0) := by
    rw [← ha0]; exact ordGE_nfPoly_sub a N
  -- the expansion is its own normal form (`U = z`)
  have hU : OrdGE 2 (MvPolynomial.X 0 - MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) := by
    simpa using ordGE_zero_poly 2
  have hconjP : (fun z => ev (MvPolynomial.X 0) (ev (nfPoly a N) z) -
      ev (nfPoly a N) (ev (MvPolynomial.X 0) z)) =O[𝓝 0] (fun z : ℂ => ‖z‖ ^ (N + 1)) :=
    (isBigO_zero _ _).congr_left fun z => by simp
  have hρ0 : ∀ i, 1 ≤ i → i < p → radialCoeff a N i = 0 := fun i hi hip => by
    rw [hadef, radialCoeff_nsCoeffs ω c hp hi hip.le, ite_eq_right hip.ne]
  have hρp : radialCoeff a N p = 4 * Real.pi * c := by
    rw [hadef, radialCoeff_nsCoeffs ω c hp hp le_rfl, ite_eq_left rfl]
  have hφ : HasStrictFDerivAt (fun _ : ℝ² => (0 : Fin 4 → ℝ)) (0 : ℝ² →L[ℝ] (Fin 4 → ℝ)) 0 :=
    hasStrictFDerivAt_const _ _
  refine ⟨K, hK, τ, r₁, hr₁0, hPp, hPD, fun ξ hξ hξ1 => ?_, fun x hx => ?_, fun hc => ?_,
    fun hc => ?_, fun hc => ?_⟩
  · have h := hsec ξ (hξ.trans_le (min_le_left _ _)) hξ1
    exact ⟨h.1, h.2.1⟩
  · exact hplane x ((hVn x).trans_lt hx)
  rotate_left
  · obtain ⟨y, hy, hWy, -, hv⟩ := ns_escape_of_jet hPp hPD hμ (N := N) (by omega) hres
      (nsSectionMatrix_nsV ω) (nsW_nsSectionMatrix ω) nsW_nsV (nsDeflated_mulVec ω)
      schurStable_nsDeflated hρ hb hφ rfl (fun _ => map_zero nsW) hD hPf hs
    refine ⟨y, hy.congr_left fun x => sub_zero _, hWy, fun ε hε0 hε1 => ?_⟩
    obtain ⟨r₀, hr₀, he⟩ := hv (MvPolynomial.X 0) a N hU ha0 hconjP p hp le_rfl hρ0
      (by rw [hρp]; nlinarith [Real.pi_pos]) ε hε0 hε1
    refine ⟨r₀, hr₀, fun s hs0 hsr x hx0 hxs => ⟨(he s hs0 hsr x hx0 hxs).1,
      fun T hT hTn => ?_⟩⟩
    have h := (he s hs0 hsr x hx0 hxs).2 T hT hTn
    have hsq : nfSq (MvPolynomial.X 0) x ^ p = ‖x‖ ^ (2 * p) := by
      rw [nfSq, ev_X0, Map.norm_cplx, pow_mul]
    rw [hsq, hρp] at h
    exact h
  · -- the plane itself: the planar return map `Fp` and the flow between returns
    set Fp : ℝ² → ℝ² := fun x => nsW (F (nsCycle 0 + nsV x) - nsCycle 0) with hFpdef
    have hWp : nsW (nsCycle 0) = 0 := by ext i; fin_cases i <;> simp [nsW, hp0]
    have hFp : (fun x : ℝ² => Map.cplx (Fp x) - ev (nfPoly a N) (Map.cplx x)) =O[𝓝 0]
        fun x => ‖x‖ ^ (N + 1) := by
      refine IsBigO.of_bound C ?_
      filter_upwards [hev] with x hx
      set ξ := nsCycle 0 + nsV x with hξ
      have hξr : ‖ξ - nsCycle 0‖ < r := by
        rw [hξ, add_sub_cancel_left]
        exact ((hVn x).trans_lt (hx.1.trans_le (min_le_left _ _))).trans_le (min_le_left _ _)
      have hξ1 : ξ 1 = 0 := by simp [hξ, hp0, nsV_apply]
      have hw : toComplex (pr2 ξ) = Map.cplx x := by
        apply Complex.ext <;> simp [hξ, hp0, nsV_apply, toComplex, Map.cplx]
      have hret := (hsec ξ hξr hξ1).2.2.1
      rw [hw, Map.norm_cplx] at hret
      have hx5 : ‖x‖ ^ (2 * p + 3) ≤ ‖x‖ ^ (N + 1) :=
        pow_le_pow_of_le_one (norm_nonneg _) hx.2.le (by omega)
      have e : Map.cplx (Fp x) - ev (nfPoly a N) (Map.cplx x) = toComplex (pr2 (F ξ)) -
          μ * (Map.cplx x + ((2 * Real.pi * c * ‖x‖ ^ (2 * p) : ℝ) : ℂ) * Map.cplx x) := by
        show Map.cplx (nsW (F ξ - nsCycle 0)) - ev (nfPoly a N) (Map.cplx x) = _
        rw [map_sub, hWp, sub_zero, cplx_nsW, hadef, ev_nsCoeffs ω c hp, Map.norm_cplx]
      rw [e, norm_pow, norm_norm]
      exact hret.trans (mul_le_mul_of_nonneg_left hx5 hC)
    obtain ⟨hstep, hconj⟩ := conj_of_expansion hPf hFp hU hconjP
    have hneg : radialCoeff a N p < 0 := by rw [hρp]; nlinarith [Real.pi_pos]
    have hLAS := (neimarkSacker_of_normalForm hμ hU ha0 hstep hconj hp (by omega) hρ0).1 hneg
    obtain ⟨δa, hδa, hst⟩ := hLAS.1 r₁ hr₁0
    obtain ⟨δ₂, hδ₂, ht⟩ := ns_rate_tendsto hμ hU ha0 hstep hconj hp (by omega) hρ0 hneg
    refine ⟨min δa δ₂, lt_min hδa hδ₂, fun x hx0 hx => ?_⟩
    set ξ := nsCycle 0 + nsV x with hξ
    have hxa : ‖x - 0‖ < δa := by rw [sub_zero]; exact hx.trans_le (min_le_left _ _)
    have hsmall : ∀ k, ‖nsV (Fp^[k] x)‖ < r₁ := fun k =>
      (hVn _).trans_lt (by simpa using hst x hxa k)
    -- the returns stay on the plane
    have horb : ∀ k, F^[k] ξ = nsCycle 0 + nsV (Fp^[k] x) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hplane _ (hsmall k),
          Function.iterate_succ_apply']
        show _ = nsCycle 0 + nsV (nsW (F (nsCycle 0 + nsV (Fp^[k] x)) - nsCycle 0))
        rw [map_sub nsW, hWp, sub_zero]
    have hWk : ∀ k, nsW (F^[k] ξ - nsCycle 0) = Fp^[k] x := fun k => by
      rw [horb, add_sub_cancel_left, nsW_nsV]
    have hL : (1 / ((p : ℝ) * -radialCoeff a N p)) = 1 / (p * -(4 * Real.pi * c)) := by
      rw [hρp]
    have htk := (ht x hx0 (hx.trans_le (min_le_right _ _))).2
    rw [hL] at htk
    refine ⟨fun k => by rw [hWk]; exact horb k, htk.congr fun k => by rw [hWk], fun X hX hX0 => ?_⟩
    -- the returns are the flow at the times `2πk`
    have hXk : ∀ k : ℕ, F^[k] ξ = X (2 * Real.pi * k) := by
      intro k
      induction k with
      | zero => rw [Function.iterate_zero_apply, Nat.cast_zero, mul_zero, hX0]
      | succ k ih =>
        set η := X (2 * Real.pi * k) with hη
        have hηr : ‖η - nsCycle 0‖ < r := by
          rw [← ih, horb, add_sub_cancel_left]; exact (hsmall k).trans_le (min_le_left _ _)
        have hη1 : η 1 = 0 := by rw [← ih, horb]; simp [hp0, nsV_apply]
        have hτη := (hsec η hηr hη1).2.2.2
        have hint : IsIntegralCurveOn (fun t => X (2 * Real.pi * k + t))
            (fun _ => LocalField.localField (fun _ => nsField ω c p) 6 0) (Ici 0) :=
          fun t _ => ((hX (2 * Real.pi * k + t)).comp_const_add _ _).hasDerivWithinAt
        have h := poincareMap_eq hK τ hint (by
          simp only [add_zero]; rw [← hη, hτη]; positivity)
        simp only [add_zero] at h
        rw [Function.iterate_succ_apply', ih]
        calc F η = X (2 * Real.pi * k + τ η) := h
          _ = X (2 * Real.pi * ((k + 1 : ℕ) : ℝ)) := by rw [hτη]; congr 1; push_cast; ring
    refine ⟨hXk, ?_⟩
    have hcyc : ∀ t, ‖nsCycle t‖ ≤ 6 := fun t => by
      rw [nsCycle]
      refine (norm_join_le _ _).trans ?_
      rw [norm_zero, add_zero]
      linarith [norm_unitCycle_le t]
    have hxs : ∀ t, HasDerivAt nsCycle
        (LocalField.localField (fun _ => nsField ω c p) 6 0 (nsCycle t)) t := fun t => by
      rw [LocalField.localField_eq (hcyc t)]; exact hasDerivAt_nsCycle ω c p t
    -- the rate of the full deviation at the returns
    set L := 1 / ((p : ℝ) * -(4 * Real.pi * c)) with hLdef
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hL0 : 0 < L := by
      rw [hLdef]; exact one_div_pos.mpr (mul_pos hp' (by nlinarith [Real.pi_pos]))
    set G := ‖nsW‖ ^ (2 * p) + 1 with hG
    have hG0 : 0 < G := by positivity
    have hrate : ∀ᶠ k : ℕ in atTop,
        L / 2 / G ≤ k * ‖X (2 * Real.pi * k) - nsCycle 0‖ ^ (2 * p) ∧
          (k : ℝ) * ‖X (2 * Real.pi * k) - nsCycle 0‖ ^ (2 * p) ≤ 2 * L := by
      filter_upwards [htk.eventually (Ioo_mem_nhds (by linarith : L / 2 < L)
        (by linarith : L < 2 * L))] with k hk
      rw [← hXk, horb, add_sub_cancel_left]
      have hk' : L / 2 < k * ‖Fp^[k] x‖ ^ (2 * p) ∧ (k : ℝ) * ‖Fp^[k] x‖ ^ (2 * p) < 2 * L := by
        simpa only [hWk, Set.mem_Ioo] using hk
      set w := Fp^[k] x
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hup : ‖nsV w‖ ^ (2 * p) ≤ ‖w‖ ^ (2 * p) :=
        pow_le_pow_left₀ (norm_nonneg _) (hVn w) _
      have hlo : ‖w‖ ^ (2 * p) ≤ G * ‖nsV w‖ ^ (2 * p) := by
        have h1 : ‖w‖ ≤ ‖nsW‖ * ‖nsV w‖ := by
          have := nsW.le_opNorm (nsV w); rwa [nsW_nsV] at this
        calc ‖w‖ ^ (2 * p) ≤ (‖nsW‖ * ‖nsV w‖) ^ (2 * p) :=
              pow_le_pow_left₀ (norm_nonneg _) h1 _
          _ = ‖nsW‖ ^ (2 * p) * ‖nsV w‖ ^ (2 * p) := mul_pow _ _ _
          _ ≤ G * ‖nsV w‖ ^ (2 * p) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ hG0]
        nlinarith [hk'.1, mul_le_mul_of_nonneg_left hlo hk0]
      · nlinarith [hk'.2, mul_le_mul_of_nonneg_left hup hk0]
    obtain ⟨A, B, hA, hev'⟩ := ReturnRate.rate_between_returns hK hX hxs
      (t := fun k : ℕ => 2 * Real.pi * k) Real.two_pi_pos (fun k => by
        have e : 2 * Real.pi * ((k + 1 : ℕ) : ℝ) - 2 * Real.pi * k = 2 * Real.pi := by
          push_cast; ring
        exact ⟨e.ge, e.le⟩) (by positivity) hrate
    refine ⟨A, B, hA, hev'.mono fun k hk s hs => hk s ?_⟩
    simpa [Nat.cast_succ] using hs
  obtain ⟨y, hy, hWy, -, hv⟩ := ns_rate_of_jet hPp hPD hμ (N := N) (by omega) hres
    (nsSectionMatrix_nsV ω) (nsW_nsSectionMatrix ω) nsW_nsV (nsDeflated_mulVec ω)
    schurStable_nsDeflated hρ hb hφ rfl (fun _ => map_zero nsW) hD hPf hs
  obtain ⟨δ, hδ, hsurf, hdich⟩ := hv (MvPolynomial.X 0) a N hU ha0 hconjP p hp le_rfl hρ0
    (by rw [hρp]; nlinarith [Real.pi_pos])
  rw [hρp] at hsurf hdich
  exact ⟨y, hy.congr_left fun x => sub_zero _, hWy, δ, hδ, hsurf, hdich⟩

end powerlib.Periodic.NeimarkSackerCyclesRate
