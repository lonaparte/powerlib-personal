import theorem.Periodic.NeimarkSackerCyclesReturnMap
import theorem.Periodic.NeimarkSackerRateReduction
import theorem.Map.NeimarkSackerFirstCoeff

/-! # The rate and the escape time at the cycles of `nsField` (cubic transverse term)

`theorem/Periodic/NeimarkSackerCyclesReturnMap.lean` (`nsField_poincareMap`) gives the smooth
Poincaré map `Π` of the flow `nsField ω c p` (cut off outside the ball of radius `6`) at the cycle
point `p₀ = (1, 0, 0, 0)` on the section `{ξ₁ = 0}`, with its jet and the expansion
`Z₂(Π ξ) = μ (w + 2πc |w|^{2p} w) + O(|w|^{2p+3})`, `μ = e^{2πiω}`.
`theorem/Periodic/NeimarkSackerRateReduction.lean` (`ns_rate_of_jet`, `ns_escape_of_jet`) proves
the algebraic rate and the escape time at the Poincaré map of a periodic orbit under explicit
hypotheses (splitting, deflation, candidate surface, planar expansion). This module discharges
them for `p = 1`:

* **The Jacobian** (`nsSectionMatrix_eq`): the monodromy of the cut-off field along the cycle is
  that of `nsField` (`LocalField.fderiv_localField_eq` on the cycle, `monodromy_nsField`), and
  the section matrix is `diag(e^{−4π}, 0) ⊕ R(2πω)`; the splitting is the `z₂`-plane
  (`nsV`, `nsW`), the deflated matrix `diag(e^{−4π}, 0, 0, 0)` is Schur stable.
* **The candidate is the invariant plane** `z₁ = (1, 0)`: a solution from `p₀ + V x` is
  `(unitCycle t, z₂(t))` (`isIntegralCurveOn_join`), so `Π(p₀ + V x) = p₀ + V(W(Π(p₀ + V x)))`;
  the jet of `Π` agrees with `Π` up to `O(‖x‖⁴)` on the plane, so the candidate `φ = 0` has the
  defect `O(‖x‖⁴)` and the planar expansion is the cubic `μ z + 2πc μ z² z̄` (`nsCubic`) up to
  `O(|z|⁴)` — no closed form of `PoincareMapJet.poincareJet` is needed.
* **The coefficient** (`NeimarkSackerFirstCoeff.normalForm_coeff_one`): every normal form has
  `a₁ = nsCoeff μ g = 2πc μ`, so `ρ₁ = 2 Re(μ̄ a₁) = 4πc = 2 ℓ₁`, `ℓ₁ = 2πc`.
* **The verdicts** (`nsField_rate`): under `μᵐ ≠ 1` (`1 ≤ m ≤ 4`), for `c < 0` the returns obey
  `k ‖W(Πᵏ ξ − p₀)‖² → 1/(4π|c|)` on a surface through `p₀` and every return sequence near `p₀`
  either converges geometrically or has this rate; for `c > 0` the transverse coordinate leaves
  every small disc, with the exit time `T ≈ 1/(4πc |w₀|²)`.

Scope.
* Only the cubic case `p = 1`. For `p ≥ 2` the planar expansion is `μ z (1 + 2πc |z|^{2p})`
  as well, but `ns_rate_of_jet` produces its own normal form, and the invariance of the first
  nonvanishing radial coefficient `ρ_p` beyond `ρ₁` (`NeimarkSackerFirstCoeff`) is not in the
  library; the statement would need `ns_rate_of_jet` to accept a given normal form.
* The rate is that of the returns to the section, in the transverse coordinate `W = (ξ₂, ξ₃)`;
  the surface `y` is the one built by `NeimarkSackerJetCandidate` (`y = O(‖x‖³)`), not the
  invariant plane itself, which is stated separately.
* Generic mathematics; no model family.

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §4.7, §5.4; the open item
of `theorem/Periodic/NeimarkSackerCyclesReturnMap.lean` (Scope: "the verdict and rate theorems
(`NeimarkSackerRateReduction.ns_rate_of_jet`) are not instantiated for it"); wave-14 brief H5c,
item 1.

Results.
* `nsV`, `nsW`, `nsSectionMatrix`, `nsDeflated`, `nsCubic`.
* `nsV_apply`, `cplx_nsW`, `exp_two_pi_mul_I`, `nsSectionMatrix_nsV`, `nsW_nsSectionMatrix`,
  `nsW_nsV`, `nsDeflated_mulVec`, `schurStable_nsDeflated` (private).
* **`nsSectionMatrix_eq`** — the Jacobian of the Poincaré map of the cut-off field.
* **`nsField_rate`** — the rate (`c < 0`) and the escape time (`c > 0`) of the returns.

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
  NeimarkSackerRateReduction Map.NeimarkSackerHigher Map.NeimarkSackerFirstCoeff
  Map.NeimarkSackerRate
open scoped Matrix

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The transverse plane `z₂` of `ℝ⁴`: `x ↦ (0, 0, x₀, x₁)`. -/
def nsV : ℝ² →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi ![0, 0, EuclideanSpace.proj 0, EuclideanSpace.proj 1]

/-- The transverse coordinate `ξ ↦ (ξ₂, ξ₃)` of `ℝ⁴`. -/
def nsW : (Fin 4 → ℝ) →L[ℝ] ℝ² :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm : (Fin 2 → ℝ) →L[ℝ] ℝ²).comp pr2

/-- The Jacobian `diag(e^{−4π}, 0) ⊕ R(2πω)` of the Poincaré map of `nsField ω c 1` at the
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
@[tmio T, powerlib_foundation] theorem nsSectionMatrix_eq (ω c : ℝ) :
    sectionMatrix (monodromy (variationalMatrix
          (LocalField.localField (fun _ => nsField ω c 1) 6 0) nsCycle) (2 * Real.pi) 0)
          (LocalField.localField (fun _ => nsField ω c 1) 6 0 (nsCycle 0)) =
      nsSectionMatrix ω := by
  have hcyc : ∀ t, ‖nsCycle t‖ < 6 := fun t => by
    rw [nsCycle]
    refine (norm_join_le _ _).trans_lt ?_
    rw [norm_zero, add_zero]
    linarith [norm_unitCycle_le t]
  have hvar : variationalMatrix (LocalField.localField (fun _ => nsField ω c 1) 6 0) nsCycle =
      variationalMatrix (nsField ω c 1) nsCycle := funext fun t => by
    rw [variationalMatrix, variationalMatrix, LocalField.fderiv_localField_eq (hcyc t)]
  have hp0 : nsCycle 0 = ![1, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [nsCycle, NeimarkSackerCycles.join, unitCycle]
  have hf0 : LocalField.localField (fun _ => nsField ω c 1) 6 0 (nsCycle 0) =
      ![0, 1, 0, 0] := by
    rw [LocalField.localField_eq (hcyc 0).le, hp0]
    funext i
    fin_cases i <;> simp [nsField, NeimarkSackerCycles.join, planarField, sqr, Transform.J,
      dotProduct, Fin.sum_univ_two]
  rw [hvar, monodromy_nsField le_rfl, fundMat_two_pi, hf0]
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

/-- The cubic planar expansion `w ↦ μ w + 2πc μ w² w̄` (`μ = e^{2πiω}`) of the return map. -/
def nsCubic (ω c : ℝ) : MvPolynomial (Fin 2) ℂ :=
  C (Complex.exp (2 * Real.pi * ω * Complex.I)) * X 0 +
    monomial (mono 2 1) (2 * Real.pi * c * Complex.exp (2 * Real.pi * ω * Complex.I))

/-- **The rate and the escape time at the cycles of `nsField ω c 1`.** Let `μ = e^{2πiω}` with
`μᵐ ≠ 1` for `1 ≤ m ≤ 4`. The cut-off field has a Poincaré map `Π` (`nsField_poincareMap`) with
`Π(p₀) = p₀`, `p₀ = (1, 0, 0, 0)`, Jacobian `nsSectionMatrix ω`, equal near `p₀` on the section
`{ξ₁ = 0}` to the time-`2π` map of `nsField`, and leaving the plane `p₀ + V x` invariant. With
`ρ₁ = 4πc` (`ℓ₁ = 2πc`):
* `c < 0`: there are a surface `y = O(‖x‖³)` (`W ∘ y = 0`) and `δ > 0` such that the returns of
  `p₀ + V x + y x` (`0 < ‖x‖ < δ`) stay on it with `k ‖W(Πᵏ − p₀)‖² → 1/(4π|c|)`, and every
  `‖e‖ < δ` has geometric convergence of `Πᵏ(p₀ + e)` or the same rate;
* `c > 0`: for a near-identity `U` and every `0 < ε < 1` there is `r₀` such that for
  `0 < s ≤ r₀`, `0 < ‖x‖ < s`, the transverse coordinate of the returns of `p₀ + V x + y x` leaves
  the punctured disc of radius `s`, on the surface, and every exit time `T` satisfies
  `|U(x)|^{−2} − 4/s² ≤ (1 + ε) 4πc T`, `(1 − ε) 4πc (T − 1) ≤ |U(x)|^{−2}`. -/
@[tmio T, powerlib_foundation] theorem nsField_rate (ω c : ℝ)
    (hres : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → Complex.exp (2 * Real.pi * ω * Complex.I) ^ m ≠ 1) :
    ∃ K : NNReal, ∃ hK : LipschitzWith K (LocalField.localField (fun _ => nsField ω c 1) 6 0),
    ∃ τ : (Fin 4 → ℝ) → ℝ, ∃ r : ℝ, 0 < r ∧
      poincareMap hK τ (nsCycle 0) = nsCycle 0 ∧
      HasStrictFDerivAt (poincareMap hK τ)
        (Matrix.toLin' (nsSectionMatrix ω)).toContinuousLinearMap (nsCycle 0) ∧
      (∀ ξ : Fin 4 → ℝ, ‖ξ - nsCycle 0‖ < r → ξ 1 = 0 →
        (∀ x : ℝ → Fin 4 → ℝ, x 0 = ξ → IsIntegralCurveOn x (fun _ => nsField ω c 1) (Ici 0) →
          poincareMap hK τ ξ = x (2 * Real.pi)) ∧ poincareMap hK τ ξ 1 = 0) ∧
      (∀ x : ℝ², ‖x‖ < r → poincareMap hK τ (nsCycle 0 + nsV x) =
        nsCycle 0 + nsV (nsW (poincareMap hK τ (nsCycle 0 + nsV x)))) ∧
      (c < 0 → ∃ y : ℝ² → (Fin 4 → ℝ), y =O[𝓝 0] (fun x => ‖x‖ ^ 3) ∧ (∀ x, nsW (y x) = 0) ∧
        ∃ δ > 0,
          (∀ x : ℝ², x ≠ 0 → ‖x‖ < δ →
            (∀ k, (poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + y x)) - nsCycle 0 =
              nsV (nsW ((poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + y x)) - nsCycle 0)) +
              y (nsW ((poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + y x)) - nsCycle 0))) ∧
            Tendsto (fun k : ℕ => (k : ℝ) *
              ‖nsW ((poincareMap hK τ)^[k] (nsCycle 0 + (nsV x + y x)) - nsCycle 0)‖ ^ 2)
              atTop (𝓝 (1 / (-(4 * Real.pi * c))))) ∧
          ∀ e : Fin 4 → ℝ, ‖e‖ < δ →
            (∃ C ϑ : ℝ, 0 ≤ ϑ ∧ ϑ < 1 ∧
              ∀ k, ‖(poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0‖ ≤ C * ϑ ^ k) ∨
            Tendsto (fun k : ℕ => (k : ℝ) *
              ‖nsW ((poincareMap hK τ)^[k] (nsCycle 0 + e) - nsCycle 0)‖ ^ 2) atTop
              (𝓝 (1 / (-(4 * Real.pi * c))))) ∧
      (0 < c → ∃ (U : MvPolynomial (Fin 2) ℂ) (y : ℝ² → (Fin 4 → ℝ)),
        OrdGE 2 (U - MvPolynomial.X 0) ∧ y =O[𝓝 0] (fun x => ‖x‖ ^ 3) ∧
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
            (nfSq U x)⁻¹ - 4 / s ^ 2 ≤ (1 + ε) * (4 * Real.pi * c) * T ∧
            (1 - ε) * (4 * Real.pi * c) * (T - 1) ≤ (nfSq U x)⁻¹) := by
  set μ := Complex.exp (2 * Real.pi * ω * Complex.I) with hμdef
  obtain ⟨C, hC, hPm⟩ := nsField_poincareMap c le_rfl (N := 3) (by norm_num)
  obtain ⟨K, hK, τ, r, hr, hPp, hPD, ⟨C', ρ, hρ, hb⟩, hsec⟩ := hPm ω
  set μ := Complex.exp (2 * Real.pi * ω * Complex.I) with hμdef
  obtain ⟨C, hC, hPm⟩ := nsField_poincareMap c le_rfl (N := 3) (by norm_num)
  obtain ⟨K, hK, τ, r, hr, hPp, hPD, ⟨C', ρ, hρ, hb⟩, hsec⟩ := hPm ω
  rw [nsSectionMatrix_eq] at hPD hb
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
    obtain ⟨x', hx'0, hx', -⟩ := nsField_exists_unique ω c 1 hξ2
    have hu : IsIntegralCurveOn unitCycle
        (fun _ => planarField (fun _ => 1) (fun s => 1 - s)) (Ici 0) :=
      fun t _ => (hasDerivAt_unitCycle rfl (by norm_num) t).hasDerivWithinAt
    have hj := isIntegralCurveOn_join (c := c) (p := 1) hu (isIntegralCurveOn_pr hx').2
    have hj0 : (fun t => join (unitCycle t) (pr2 (x' t))) 0 = ξ := by
      show join (unitCycle 0) (pr2 (x' 0)) = ξ
      rw [hx'0]
      funext i; fin_cases i <;> simp [hξ, hp0, nsV_apply, NeimarkSackerCycles.join, unitCycle]
    have hF := (hsec ξ hξr hξ1).1 _ hj0 hj
    rw [hF]
    funext i; fin_cases i <;> simp [hp0, nsV_apply, nsW, NeimarkSackerCycles.join, unitCycle]
  set Pj := poincareJet (LocalField.localField (fun _ => nsField ω c 1) 6 0) nsCycle
    (2 * Real.pi) with hPj
  have hjet : ∀ e : Fin 4 → ℝ, ‖e‖ ≤ ρ →
      ‖jetPoly (nsSectionMatrix ω) Pj 3 e - (F (nsCycle 0 + e) - nsCycle 0)‖ ≤
        |C'| * ‖e‖ ^ 4 := fun e he => by
    rw [jetPoly, norm_sub_rev]
    calc _ = ‖F (nsCycle 0 + e) - nsCycle 0 - nsSectionMatrix ω *ᵥ e -
          ∑ j ∈ Finset.Icc 2 3, Pj j (fun _ => e)‖ := by congr 1; abel
      _ ≤ C' * ‖e‖ ^ (3 + 1) := hb e he
      _ ≤ |C'| * ‖e‖ ^ 4 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hev : ∀ᶠ x : ℝ² in 𝓝 0, ‖x‖ < min r₁ ρ ∧ ‖x‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ²) (lt_min hr₁0 hρ),
      Metric.ball_mem_nhds (0 : ℝ²) one_pos] with x hx h1x
    rw [Metric.mem_ball, dist_zero_right] at hx h1x
    exact ⟨hx, h1x⟩
  have hWp : nsW (nsCycle 0) = 0 := by ext i; fin_cases i <;> simp [nsW, hp0]
  -- on the plane, the jet is the return map up to `E = O(‖x‖⁴)`
  have hsplit : ∀ x : ℝ², ‖x‖ < min r₁ ρ →
      jetPoly (nsSectionMatrix ω) Pj 3 (nsV x) =
        (jetPoly (nsSectionMatrix ω) Pj 3 (nsV x) - (F (nsCycle 0 + nsV x) - nsCycle 0)) +
          nsV (nsW (F (nsCycle 0 + nsV x))) ∧
      ‖jetPoly (nsSectionMatrix ω) Pj 3 (nsV x) - (F (nsCycle 0 + nsV x) - nsCycle 0)‖ ≤
        |C'| * ‖x‖ ^ 4 := fun x hx => by
    have hx1 : ‖nsV x‖ < r₁ := (hVn x).trans_lt (hx.trans_le (min_le_left _ _))
    have hx2 : ‖nsV x‖ ≤ ρ := ((hVn x).trans_lt (hx.trans_le (min_le_right _ _))).le
    refine ⟨?_, (hjet _ hx2).trans ?_⟩
    · have h := hplane x hx1
      rw [← add_sub_cancel_left (nsCycle 0) (nsV (nsW (F (nsCycle 0 + nsV x)))), ← h]
      abel
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hVn x) 4)
        (abs_nonneg _)
  have hD : (fun x : ℝ² => jetPoly (nsSectionMatrix ω) Pj 3 (nsV x + (fun _ => 0) x) -
      nsV (nsW (jetPoly (nsSectionMatrix ω) Pj 3 (nsV x + (fun _ => 0) x))) -
      (fun _ => (0 : Fin 4 → ℝ)) (nsW (jetPoly (nsSectionMatrix ω) Pj 3
        (nsV x + (fun _ => 0) x)))) =O[𝓝 0] fun x => ‖x‖ ^ 3 := by
    refine IsBigO.of_bound (|C'| * (1 + ‖nsV‖ * ‖nsW‖)) ?_
    filter_upwards [hev] with x hx
    simp only [add_zero, sub_zero]
    obtain ⟨h1, h2⟩ := hsplit x hx.1
    set E := jetPoly (nsSectionMatrix ω) Pj 3 (nsV x) - (F (nsCycle 0 + nsV x) - nsCycle 0)
    have hid : jetPoly (nsSectionMatrix ω) Pj 3 (nsV x) -
        nsV (nsW (jetPoly (nsSectionMatrix ω) Pj 3 (nsV x))) = E - nsV (nsW E) := by
      rw [h1, map_add, map_add, nsW_nsV]; abel
    rw [hid, norm_pow, norm_norm]
    have hVW : ‖nsV (nsW E)‖ ≤ ‖nsV‖ * ‖nsW‖ * ‖E‖ :=
      (nsV.le_opNorm _).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (nsW.le_opNorm _) (norm_nonneg _))
    have hx4 : ‖x‖ ^ 4 ≤ ‖x‖ ^ 3 := pow_le_pow_of_le_one (norm_nonneg _) hx.2.le (by norm_num)
    have hVW0 : 0 ≤ ‖nsV‖ * ‖nsW‖ := by positivity
    calc ‖E - nsV (nsW E)‖ ≤ ‖E‖ + ‖nsV‖ * ‖nsW‖ * ‖E‖ := (norm_sub_le _ _).trans (by linarith)
      _ = (1 + ‖nsV‖ * ‖nsW‖) * ‖E‖ := by ring
      _ ≤ (1 + ‖nsV‖ * ‖nsW‖) * (|C'| * ‖x‖ ^ 4) := by gcongr
      _ ≤ (1 + ‖nsV‖ * ‖nsW‖) * (|C'| * ‖x‖ ^ 3) := by gcongr
      _ = |C'| * (1 + ‖nsV‖ * ‖nsW‖) * ‖x‖ ^ 3 := by ring
  have hs : (fun x : ℝ² => Map.cplx (nsW (jetPoly (nsSectionMatrix ω) Pj 3
      (nsV x + (fun _ => 0) x))) - ev (nsCubic ω c) (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ (3 + 1) := by
    refine IsBigO.of_bound (‖nsW‖ * |C'| + C) ?_
    filter_upwards [hev] with x hx
    simp only [add_zero]
    obtain ⟨h1, h2⟩ := hsplit x hx.1
    set E := jetPoly (nsSectionMatrix ω) Pj 3 (nsV x) - (F (nsCycle 0 + nsV x) - nsCycle 0)
    set ξ := nsCycle 0 + nsV x with hξ
    have hxr : ‖x‖ < r₁ := hx.1.trans_le (min_le_left _ _)
    have hξr : ‖ξ - nsCycle 0‖ < r := by
      rw [hξ, add_sub_cancel_left]
      exact ((hVn x).trans_lt hxr).trans_le (min_le_left _ _)
    have hξ1 : ξ 1 = 0 := by simp [hξ, hp0, nsV_apply]
    have hw : toComplex (pr2 ξ) = Map.cplx x := by
      apply Complex.ext <;> simp [hξ, hp0, nsV_apply, toComplex, Map.cplx]
    have hret := (hsec ξ hξr hξ1).2.2
    rw [hw] at hret
    set w := Map.cplx x with hwdef
    have hwn : ‖w‖ = ‖x‖ := Map.norm_cplx x
    have hev' : ev (nsCubic ω c) w = μ * (w + ((2 * Real.pi * c * ‖w‖ ^ (2 * 1) : ℝ) : ℂ) * w) := by
      have hn : (‖w‖ : ℂ) ^ 2 = w * conj w := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      simp only [nsCubic, ev_add, ev_mul, ev_C, ev_X0, ev_monomial, mono_zero, mono_one]
      push_cast
      rw [pow_one, hn, hμdef]
      ring
    have hsum : Map.cplx (nsW (jetPoly (nsSectionMatrix ω) Pj 3 (nsV x))) - ev (nsCubic ω c) w =
        Map.cplx (nsW E) + (toComplex (pr2 (F ξ)) -
          μ * (w + ((2 * Real.pi * c * ‖w‖ ^ (2 * 1) : ℝ) : ℂ) * w)) := by
      rw [h1, map_add, nsW_nsV, Map.cplx_add, cplx_nsW (F ξ), hev']
      ring
    rw [hsum, norm_pow, norm_norm]
    have hE : ‖Map.cplx (nsW E)‖ ≤ ‖nsW‖ * (|C'| * ‖x‖ ^ 4) := by
      rw [Map.norm_cplx]
      exact (nsW.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    have hx5 : ‖x‖ ^ 5 ≤ ‖x‖ ^ 4 := pow_le_pow_of_le_one (norm_nonneg _) hx.2.le (by norm_num)
    rw [hwn] at hret
    calc _ ≤ ‖Map.cplx (nsW E)‖ + ‖toComplex (pr2 (F ξ)) -
          μ * (w + ((2 * Real.pi * c * ‖w‖ ^ (2 * 1) : ℝ) : ℂ) * w)‖ := norm_add_le _ _
      _ ≤ ‖nsW‖ * (|C'| * ‖x‖ ^ 4) + C * ‖x‖ ^ 5 := by
          rw [hwn]; exact add_le_add hE hret
      _ ≤ ‖nsW‖ * (|C'| * ‖x‖ ^ 4) + C * ‖x‖ ^ 4 := by gcongr
      _ = (‖nsW‖ * |C'| + C) * ‖x‖ ^ (3 + 1) := by ring
  have hPf : OrdGE 2 (nsCubic ω c - MvPolynomial.C μ * MvPolynomial.X 0) := by
    rw [nsCubic, add_sub_cancel_left]
    exact ordGE_monomial _ (by rw [degree_mono]; norm_num)
  have hg : ∀ j k : ℕ, 2 ≤ j + k → (nsCubic ω c).coeff (mono j k) =
      if mono 2 1 = mono j k then 2 * Real.pi * c * μ else 0 := fun j k h => by
    rw [← coeff_sub_C_mul_X μ h, nsCubic, add_sub_cancel_left, MvPolynomial.coeff_monomial]
  have hne : ∀ j k : ℕ, (j, k) ≠ (2, 1) → mono 2 1 ≠ mono j k := fun j k hk h => by
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    simp only [mono_zero, mono_one] at h0 h1
    exact hk (by rw [← h0, ← h1])
  have hcoef : Map.nsCoeff μ (fun j k => (nsCubic ω c).coeff (mono j k)) =
      2 * Real.pi * c * μ := by
    simp only [Map.nsCoeff]
    rw [hg 2 1 (by norm_num), hg 2 0 (by norm_num), hg 1 1 (by norm_num), hg 0 2 (by norm_num)]
    simp [hne 2 0 (by decide), hne 1 1 (by decide), hne 0 2 (by decide)]
  have h1 : μ ≠ 1 := by simpa using hres 1 le_rfl (by norm_num)
  have h3 : μ ^ 3 ≠ 1 := hres 3 (by norm_num) (by norm_num)
  have hrad : ∀ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ), OrdGE 2 (U - MvPolynomial.X 0) →
      a 0 = μ → (fun z => ev U (ev (nsCubic ω c) z) - ev (nfPoly a 3) (ev U z)) =O[𝓝 0]
        (fun z => ‖z‖ ^ (3 + 1)) → radialCoeff a 3 1 = 4 * Real.pi * c := by
    intro U a hU ha0 hconj
    rw [radialCoeff_one a (by norm_num), ha0,
      normalForm_coeff_one hμ h1 h3 hPf hU ha0 (by norm_num) hconj, hcoef]
    have hmc : conj μ * μ = 1 := by
      rw [Complex.conj_mul', hμ]; norm_num
    have e : conj μ * (2 * Real.pi * c * μ) = ((2 * Real.pi * c : ℝ) : ℂ) := by
      rw [mul_left_comm, hmc, mul_one]; push_cast; ring
    rw [e, Complex.ofReal_re]
    ring
  have hφ : HasStrictFDerivAt (fun _ : ℝ² => (0 : Fin 4 → ℝ)) (0 : ℝ² →L[ℝ] (Fin 4 → ℝ)) 0 :=
    hasStrictFDerivAt_const _ _
  refine ⟨K, hK, τ, r₁, hr₁0, hPp, hPD, fun ξ hξ hξ1 => ?_, fun x hx => ?_, fun hc => ?_,
    fun hc => ?_⟩
  · have h := hsec ξ (hξ.trans_le (min_le_left _ _)) hξ1
    exact ⟨h.1, h.2.1⟩
  · exact hplane x ((hVn x).trans_lt hx)
  rotate_left
  · obtain ⟨U, a, y, hU, ha0, -, hconjP, hy, hWy, hv⟩ := ns_escape_of_jet hPp hPD hμ (N := 3)
      (by norm_num) hres (nsSectionMatrix_nsV ω) (nsW_nsSectionMatrix ω) nsW_nsV
      (nsDeflated_mulVec ω) schurStable_nsDeflated hρ hb hφ rfl (fun _ => map_zero nsW) hD hPf
      hs
    have hr1 := hrad U a hU ha0 hconjP
    refine ⟨U, y, hU, hy.congr_left fun x => sub_zero _, hWy, fun ε hε0 hε1 => ?_⟩
    obtain ⟨r₀, hr₀, he⟩ := hv 1 le_rfl (by norm_num) (fun i hi hi' => by omega)
      (by rw [hr1]; nlinarith [Real.pi_pos]) ε hε0 hε1
    refine ⟨r₀, hr₀, fun s hs0 hsr x hx0 hxs => ⟨(he s hs0 hsr x hx0 hxs).1,
      fun T hT hTn => ?_⟩⟩
    have h := (he s hs0 hsr x hx0 hxs).2 T hT hTn
    simp only [pow_one, Nat.cast_one, one_mul, hr1] at h
    exact h
  obtain ⟨U, a, y, hU, ha0, -, hconjP, hy, hWy, hv⟩ := ns_rate_of_jet hPp hPD hμ (N := 3)
    (by norm_num) hres (nsSectionMatrix_nsV ω) (nsW_nsSectionMatrix ω) nsW_nsV
    (nsDeflated_mulVec ω) schurStable_nsDeflated hρ hb hφ rfl (fun _ => map_zero nsW) hD hPf hs
  have hr1 := hrad U a hU ha0 hconjP
  obtain ⟨δ, hδ, hsurf, hdich⟩ := hv 1 le_rfl (by norm_num) (fun i hi hi' => by omega)
    (by rw [hr1]; nlinarith [Real.pi_pos])
  have hL : (1 / (((1 : ℕ) : ℝ) * -radialCoeff a 3 1)) = 1 / (-(4 * Real.pi * c)) := by
    rw [hr1, Nat.cast_one, one_mul]
  refine ⟨y, hy.congr_left fun x => sub_zero _, hWy, δ, hδ, fun x hx0 hx => ?_, fun e he => ?_⟩
  · obtain ⟨h1, h2⟩ := hsurf x hx0 hx
    rw [hL] at h2
    exact ⟨h1, h2⟩
  · rw [← hL]
    exact hdich e he

end powerlib.Periodic.NeimarkSackerCyclesRate
