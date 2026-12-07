import theorem.Dynamics.CenterReductionBT
import theorem.NormalForm.Scalar
import theorem.Periodic.FlipReduction

/-! # Instability at a saddle-node point: reduction at a simple zero eigenvalue (foundation)

At an equilibrium of `ẋ = F(x)` on `ℝⁿ` whose linearization has a simple zero eigenvalue and the
rest of its spectrum in the open left half plane, the centre manifold is a curve and the field on
it is `u̇ = a u² + o(u²)`, `a` Kuznetsov's fold coefficient `½⟨p, B(q, q)⟩`
(`NormalForm.BogdanovTakens.foldCoeff`) of a normalised null pair `(q, p)`
(`NormalForm.BogdanovTakens.IsNullPair`). **If `a ≠ 0` the equilibrium is unstable** (Lyapunov):
solutions on one side of the centre manifold leave every small ball.

Scope.
* Generic: `State n = ℝⁿ`, a field `F` of class `C²` with `F(0) = 0`, `A = DF(0)`, a normalised
  null pair `(q, p)` of `A` (`A q = 0`, `⟨p, A v⟩ = 0`, `⟨p, q⟩ = 1`) and a complex polynomial
  `r` with `det(sI − A) = s r(s)` and every root of `r` in the open left half plane (so the zero
  eigenvalue is simple and no other eigenvalue lies on the imaginary axis). The chart of the
  centre line is `ι y = y₀ q`, `π x = ⟨p, x⟩`, the projection `P = ιπ`.
* Lyapunov instability only (LeanForControl's `Unstable`); the semistability of the reduced flow
  (attraction from one side) is not stated. Other eigenvalues in the open right half plane give
  instability by linearization already; eigenvalues on the imaginary axis besides the simple zero
  (zero–Hopf, Bogdanov–Takens) are not covered. Nothing here describes a physical system
  (foundation).

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed., 2004), §3.2 (the fold
normal form), §5.1 (Theorem 5.2, the reduction principle) and §5.4 (the projection formula
`a = ½⟨p, B(q, q)⟩`); Carr, *Applications of Centre Manifold Theory* (1981), §2.4. The centre
manifold is `Dynamics.CenterManifold.exists_centerManifold`; the reduced field at second order is
`Dynamics.CenterManifold.chartField_expansion2` (`theorem/Dynamics/CenterReductionBT.lean`); the
instability transfer is `Dynamics.CenterManifold.unstable_of_unstable_chartField`
(`theorem/Dynamics/CenterReduction.lean`).

Results.
* **`Dynamics.CenterManifold.unstable_of_pow_isLittleO`**: a scalar field on `State 1`, Lipschitz
  near `0`, with `g(y) = a y₀^k + o(‖y‖^k)` and a side `σ = ±1` with `σ^{k+1} a > 0` is unstable
  at `0` (Chetaev with `W(y) = σ y₀`); `unstable_of_quadratic_isLittleO` (`k = 2`, `a ≠ 0`).
* The chart of the centre line (namespace `NormalForm.BogdanovTakens`, next to `IsNullPair`):
  `snι`, `snπ`, `snP`, `snι_apply`, `snπ_apply`, `IsNullPair.snπ_snι`, `IsNullPair.isChart`,
  `IsNullPair.snP_apply`, `IsNullPair.isCommutingProjection`, `IsNullPair.map_comp_snP`
  (`AP = 0`), `IsNullPair.snP_q`.
* The dichotomy: `IsNullPair.stablePart_hurwitz` (the stable part `A(1 − P) − P` is Hurwitz),
  **`IsNullPair.exists_dichotomy`** (`‖e^{tA}P‖ ≤ K`, `‖e^{tA}(1 − P)‖ ≤ K e^{−βt}`, `β > 0`:
  the dichotomy with `ε = 0`, since `e^{tA}P = P`), both instances of the commuting-projection
  laws `IsCommutingProjection.stablePart_hurwitz`, `IsCommutingProjection.exists_dichotomy`
  (`theorem/Dynamics/HopfDichotomy.lean`).
* **`Dynamics.CenterManifold.unstable_of_foldCoeff_ne_zero_of_charpoly`**: `F` of class `C²`,
  `F(0) = 0`, a normalised null pair `(q, p)` of `DF(0)`, `det(sI − DF(0)) = s r(s)` with `r`
  Hurwitz and `foldCoeff F 0 q p ≠ 0` ⇒ `Unstable F 0`.
-/

noncomputable section
namespace powerlib.Dynamics.CenterManifold
open Set Filter Topology Asymptotics Complex Polynomial Matrix
open scoped RealInnerProductSpace
open powerlib.NormalForm.LyapunovCoefficient powerlib.Dynamics.LyapunovPerron

/-! ## The one-dimensional law -/

/-- **The first coefficient of a scalar field decides instability.** A field `G` on `State 1`,
Lipschitz on a neighbourhood of `0`, with `G(y) = a y₀^k e₀ + o(‖y‖^k)` is unstable at `0` if a
side `σ = ±1` has `σ^{k+1} a > 0`: `W(y) = σ y₀` is positive on that side and
`Ẇ = σ^{k+1} a |y₀|^k + o(|y₀|^k) > 0` there (Chetaev). For even `k` every `a ≠ 0` has such a
side (`σ = sign a`), for odd `k` exactly `a > 0` (`σ = 1`). -/
@[tmio T, powerlib_foundation] theorem unstable_of_pow_isLittleO {G : State 1 → State 1}
    {U : Set (State 1)} {K : NNReal} (hU : U ∈ 𝓝 0) (hG : LipschitzOnWith K G U) {a σ : ℝ}
    {k : ℕ} (hσ : |σ| = 1) (ha : 0 < σ ^ (k + 1) * a)
    (hexp : (fun y => G y - (a * y 0 ^ k) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =o[𝓝 0]
      fun y => ‖y‖ ^ k) :
    Unstable G 0 := by
  have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hc : 0 < σ ^ (k + 1) * a / 2 := half_pos ha
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (hexp.def hc)
  have hW : ContDiff ℝ 1 (fun y : State 1 => σ * y 0) := by fun_prop
  refine unstable_of_chetaev_lipschitzOn (W := fun y : State 1 => σ * y 0) (r := r / 2) hU hG
    hW (half_pos hr) (fun ε hε => ?_) (fun y hy hWy => ?_)
  · refine ⟨(σ * (ε / 2)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), ?_, ?_⟩
    · rw [sub_zero, norm_smul]
      simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      rw [abs_mul, hσ, one_mul, abs_of_pos (by positivity)]
      linarith
    · show 0 < σ * ((σ * (ε / 2)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true, mul_one]
      rw [← mul_assoc, hσσ, one_mul]
      positivity
  · change 0 < σ * y 0 at hWy
    have hd : HasFDerivAt (fun y : State 1 => σ * y 0) (σ • coord (n := 1) 0) y :=
      (hasFDerivAt_coord 0 y).const_mul σ
    rw [hd.fderiv]
    simp only [_root_.smul_apply, coord_apply, smul_eq_mul]
    have hyr : dist y 0 < r := by rw [dist_eq_norm]; linarith
    have hby := hb hyr
    have e2 : (G y - (a * y 0 ^ k) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 =
        G y 0 - a * y 0 ^ k := by simp
    have hay : |y 0| = σ * y 0 := by
      rw [← abs_of_pos hWy, abs_mul, hσ, one_mul]
    rw [norm_pow, norm_norm, NormalForm.norm_state1 y, NormalForm.norm_state1, e2, hay] at hby
    have hy0 : y 0 = σ * (σ * y 0) := by rw [← mul_assoc, hσσ, one_mul]
    have e3 : σ * (a * y 0 ^ k) = σ ^ (k + 1) * a * (σ * y 0) ^ k := by
      conv_lhs => rw [hy0]
      ring
    have h1 : -|G y 0 - a * y 0 ^ k| ≤ σ * (G y 0 - a * y 0 ^ k) := by
      have h := neg_abs_le (σ * (G y 0 - a * y 0 ^ k))
      rwa [abs_mul, hσ, one_mul] at h
    have hsk : 0 < (σ * y 0) ^ k := pow_pos hWy k
    have e4 : σ * G y 0 = σ * (a * y 0 ^ k) + σ * (G y 0 - a * y 0 ^ k) := by ring
    rw [e4, e3]
    nlinarith

/-- **A quadratic scalar field is unstable.** A field `G` on `State 1`, Lipschitz on a
neighbourhood of `0`, with `G(y) = a y₀² e₀ + o(‖y‖²)` and `a ≠ 0` is unstable at `0`
(`unstable_of_pow_isLittleO` with `σ = sign a`: `W(y) = σ y₀`). -/
@[tmio T, powerlib_foundation] theorem unstable_of_quadratic_isLittleO {G : State 1 → State 1}
    {U : Set (State 1)} {K : NNReal} (hU : U ∈ 𝓝 0) (hG : LipschitzOnWith K G U) {a : ℝ}
    (ha : a ≠ 0)
    (hexp : (fun y => G y - (a * y 0 ^ 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =o[𝓝 0]
      fun y => ‖y‖ ^ 2) :
    Unstable G 0 := by
  rcases ha.lt_or_gt with ha' | ha'
  · exact unstable_of_pow_isLittleO hU hG (σ := -1) (by norm_num) (by norm_num; linarith) hexp
  · exact unstable_of_pow_isLittleO hU hG (σ := 1) (by norm_num) (by norm_num; linarith) hexp

end powerlib.Dynamics.CenterManifold

/-! ## The chart of the centre line -/

namespace powerlib.NormalForm.BogdanovTakens
open Set Filter Topology Asymptotics Complex Polynomial Matrix
open scoped RealInnerProductSpace
open powerlib.Dynamics (State)
open powerlib.Dynamics.CenterManifold
open powerlib.NormalForm.LyapunovCoefficient powerlib.Dynamics.LyapunovPerron

section Chart

variable {n : ℕ}

/-- The chart `ι y = y₀ q` of the centre line. -/
def snι (q : State n) : State 1 →L[ℝ] State n := (EuclideanSpace.proj (0 : Fin 1)).smulRight q

/-- The coordinate `π x = ⟨p, x⟩` of the centre line. -/
def snπ (p : State n) : State n →L[ℝ] State 1 :=
  (innerSL ℝ p).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

/-- The spectral projection `P = ιπ`, `P x = ⟨p, x⟩ q`. -/
def snP (q p : State n) : State n →L[ℝ] State n := (snι q).comp (snπ p)

@[tmio T, powerlib_foundation] theorem snι_apply (q : State n) (y : State 1) :
    snι q y = y 0 • q := by
  simp [snι]

@[tmio T, powerlib_foundation] theorem snπ_apply (p x : State n) :
    snπ p x = ⟪p, x⟫ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  simp [snπ]

@[tmio T, powerlib_foundation] private theorem state1_eq (y : State 1) :
    y = y 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  Periodic.FlipReduction.eq_smul_single y

variable {A : State n →L[ℝ] State n} {q p : State n}

@[tmio T, powerlib_foundation] theorem IsNullPair.snπ_snι (h : IsNullPair A q p) (y : State 1) :
    snπ p (snι q y) = y := by
  rw [snπ_apply, snι_apply, real_inner_smul_right, h.inner_p_q, mul_one, ← state1_eq]

/-- The chart of a normalised null pair is a chart of `range P`. -/
@[tmio T, powerlib_foundation] theorem IsNullPair.isChart (h : IsNullPair A q p) :
    IsChart (snP q p) (snι q) (snπ p) :=
  ⟨h.snπ_snι, fun _ => rfl⟩

@[tmio T, powerlib_foundation] theorem IsNullPair.snP_apply (x : State n) :
    snP q p x = ⟪p, x⟫ • q := by
  simp [snP, snι_apply, snπ_apply]

/-- `P = ιπ` is a projection commuting with `A` (both products vanish). -/
@[tmio T, powerlib_foundation] theorem IsNullPair.isCommutingProjection (h : IsNullPair A q p) :
    IsCommutingProjection A (snP q p) :=
  ⟨fun x => by simp [snP, h.snπ_snι],
    fun x => by rw [IsNullPair.snP_apply, IsNullPair.snP_apply, map_smul, h.map_q,
      h.inner_p_map, smul_zero, zero_smul]⟩

/-- `A P = 0`: the centre line is the kernel of `A`. -/
@[tmio T, powerlib_foundation] theorem IsNullPair.map_comp_snP (h : IsNullPair A q p) :
    A * snP q p = 0 := by
  ext1 x
  show A (snP q p x) = 0
  rw [IsNullPair.snP_apply, map_smul, h.map_q, smul_zero]

@[tmio T, powerlib_foundation] theorem IsNullPair.snP_q (h : IsNullPair A q p) :
    snP q p q = q := by
  rw [IsNullPair.snP_apply, h.inner_p_q, one_smul]

end Chart

/-! ## The centre–stable dichotomy of a simple zero eigenvalue -/

section Dichotomy

variable {n : ℕ} {A : State n →L[ℝ] State n} {q p : State n}

/-- **The stable part is Hurwitz.** If `χ_A = X r` with `r` Hurwitz, the complexified matrix of
`B = A(1 − P) − P` has the eigenvalues `−1` (on `range P`) and the roots of `r` (on
`range (1 − P)`) (`IsCommutingProjection.stablePart_hurwitz`; no null vector lies in `ker P`). -/
@[tmio T, powerlib_foundation] theorem IsNullPair.stablePart_hurwitz (hc : IsNullPair A q p)
    {r : ℂ[X]} (hchar : (cmat A).charpoly = X * r) (hr : ∀ s : ℂ, r.eval s = 0 → s.re < 0)
    (μ : ℂ) (v : Fin n → ℂ) (hv : v ≠ 0)
    (he : cmat (A * (1 - snP q p) - snP q p) *ᵥ v = μ • v) : μ.re < 0 := by
  refine hc.isCommutingProjection.stablePart_hurwitz (fun μ w hw0 hPw hw => ?_) μ v hv he
  have hdet := eval_charpoly_eq_zero_of_mulVec_eq_smul hw0 hw
  rw [hchar, eval_mul] at hdet
  rcases mul_eq_zero.mp hdet with h2 | h2
  · exfalso
    have hμ : μ = 0 := by simpa using h2
    rw [hμ] at hw
    have hr0 : r.eval 0 ≠ 0 := fun h0 => by linarith [hr 0 h0, show (0 : ℂ).re = 0 from rfl]
    have hq0 : toC q ≠ 0 := by
      intro h0
      have hq : q = 0 := by
        ext k
        have := congrFun h0 k
        simpa [toC] using this
      have h1 := hc.inner_p_q
      rw [hq, inner_zero_right] at h1
      exact zero_ne_one h1
    have hAq : cmat A *ᵥ toC q = (0 : ℂ) • toC q := by
      rw [cmat_mulVec_toC, hc.map_q, zero_smul]
      ext k
      simp [toC]
    have hchar' : (cmat A).charpoly = (X - C (0 : ℂ)) * r := by
      rw [hchar, map_zero, sub_zero]
    obtain ⟨c, hcw⟩ := eq_smul_of_charpoly hchar' hr0 hAq hq0 hw
    have hPq : cmat (snP q p) *ᵥ toC q = toC q := by rw [cmat_mulVec_toC, hc.snP_q]
    apply hw0
    rw [← hPw, hcw, Matrix.mulVec_smul, hPq]
  · exact hr μ h2

/-- **The centre–stable dichotomy of a simple zero eigenvalue.** If `(q, p)` is a normalised null
pair of `A` and `χ_A = X r` with `r` Hurwitz, the projection `P = ιπ` has the dichotomy of the
centre-manifold theorem with `ε = 0`: on the centre line `e^{tA}P = P` (`AP = 0`), so
`‖e^{tA}P‖ ≤ K` for all `t`, and `‖e^{tA}(1 − P)‖ ≤ K e^{−βt}` for `t ≥ 0`, `β > 0`; every gap
condition `kε < β` of the centre-manifold laws holds. -/
@[tmio T, powerlib_foundation] theorem IsNullPair.exists_dichotomy (hc : IsNullPair A q p)
    {r : ℂ[X]} (hchar : (cmat A).charpoly = X * r) (hr : ∀ s : ℂ, r.eval s = 0 → s.re < 0) :
    ∃ K β : ℝ, 0 < β ∧ (∀ t, ‖expFlow A t * snP q p‖ ≤ K * Real.exp (0 * |t|)) ∧
      ∀ t, 0 ≤ t → ‖expFlow A t * (1 - snP q p)‖ ≤ K * Real.exp (-(β * t)) := by
  obtain ⟨β, hβ, hd⟩ :=
    hc.isCommutingProjection.exists_dichotomy (hc.stablePart_hurwitz hchar hr)
  have hAP : A * snP q p = 0 := hc.map_comp_snP
  obtain ⟨K, hcen, hst⟩ := hd 0 ‖snP q p‖ fun t => by
    rw [expFlow_mul_eq_of_nilpotent (by rw [hAP, mul_zero]) t, hAP, smul_zero, add_zero,
      zero_mul, Real.exp_zero, mul_one]
  exact ⟨K, β, hβ, hcen, hst⟩

end Dichotomy

end powerlib.NormalForm.BogdanovTakens

/-! ## The saddle-node law -/

namespace powerlib.Dynamics.CenterManifold
open Set Filter Topology Asymptotics Complex Polynomial Matrix
open scoped RealInnerProductSpace
open powerlib.NormalForm.LyapunovCoefficient
open powerlib.NormalForm.BogdanovTakens (IsNullPair foldCoeff snι snπ snP snι_apply snπ_apply)

/-- **A saddle-node point with a nonzero fold coefficient is unstable.** Let `F` be of class `C²`
with `F(0) = 0`, let `(q, p)` be a normalised null pair of `A = DF(0)` and let
`det(sI − A) = s r(s)` with every root of `r` in the open left half plane. If Kuznetsov's fold
coefficient `a = ½⟨p, D²F(0)(q, q)⟩` (`NormalForm.BogdanovTakens.foldCoeff`) is nonzero, the
origin is unstable: the centre manifold (`exists_centerManifold`, dichotomy
`IsNullPair.exists_dichotomy`) carries `u̇ = a u² + o(u²)` (`chartField_expansion2`), unstable by
`unstable_of_quadratic_isLittleO`, and instability transfers to the full field
(`unstable_of_unstable_chartField`). -/
@[tmio T, powerlib_foundation] theorem unstable_of_foldCoeff_ne_zero_of_charpoly {n : ℕ}
    {F : State n → State n} (hF : ContDiff ℝ 2 F) (hF0 : F 0 = 0) {q p : State n}
    (hnp : IsNullPair (fderiv ℝ F 0) q p) {r : ℂ[X]}
    (hchar : (jacobianC F 0).charpoly = X * r) (hr : ∀ s : ℂ, r.eval s = 0 → s.re < 0)
    (ha : foldCoeff F 0 q p ≠ 0) : Unstable F 0 := by
  set A := fderiv ℝ F 0 with hAdef
  set f : State n → State n := fun x => F x - A x with hfdef
  have hFf : fullField A f = F := by funext x; simp [fullField, hfdef]
  have hP := hnp.isCommutingProjection
  obtain ⟨K, β, hβ, hcen, hst⟩ := hnp.exists_dichotomy hchar hr
  have hf1 : ContDiff ℝ 1 f := (hF.of_le (by norm_num)).sub A.contDiff
  have hf0 : f 0 = 0 := by simp [hfdef, hF0]
  have hDf : fderiv ℝ f 0 = 0 := by
    have h := ((hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero
      0).hasFDerivAt.sub A.hasFDerivAt
    rw [← hAdef, sub_self] at h
    exact h.fderiv
  obtain ⟨ρ, hρ, h, L, hgr, hL, htan, hinv⟩ :=
    exists_centerManifold hP le_rfl hβ hcen hst hf1 hf0 hDf
  have hc := hnp.isChart
  set Q : State n →L[ℝ] State n →L[ℝ] State n := (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ F) 0 with hQ
  have hfQ : (fun x => f x - Q x x) =o[𝓝 0] fun x => ‖x‖ ^ 2 :=
    (taylor2_isLittleO hF).congr_left fun x => by
      simp only [hfdef, hQ, hF0, zero_add, _root_.smul_apply, hAdef]
      abel
  have hexp := chartField_expansion2 (A := A) hc hfQ htan
  have hg : (fun y => chartField A f h (snι q) (snπ p) y -
      (foldCoeff F 0 q p * y 0 ^ 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =o[𝓝 0]
      fun y => ‖y‖ ^ 2 := by
    refine hexp.congr_left fun y => ?_
    have hA0 : A (snι q y) = 0 := by rw [snι_apply, map_smul, hnp.map_q, smul_zero]
    have hQq : Q (snι q y) (snι q y) = (y 0 ^ 2 / 2) • fderiv ℝ (fderiv ℝ F) 0 q q := by
      simp only [hQ, snι_apply, map_smul, _root_.smul_apply, smul_smul]
      congr 1
      ring
    rw [hA0, map_zero, zero_add, hQq, snπ_apply, real_inner_smul_right, foldCoeff]
    congr 2
    ring
  obtain ⟨R₀, hR₀, Lf, hLf⟩ := exists_lipschitzOnWith_closedBall hf1
  set r₁ := R₀ / ((1 + L) * (‖snι q‖ + 1)) with hr₁
  have hr₁0 : 0 < r₁ := by positivity
  have hr₁R : (1 + L) * ‖snι q‖ * r₁ ≤ R₀ := by
    have : (1 + L) * ‖snι q‖ * r₁ ≤ (1 + L) * (‖snι q‖ + 1) * r₁ := by gcongr; linarith
    refine this.trans (le_of_eq ?_)
    rw [hr₁]; field_simp
  obtain ⟨Lg, hLg⟩ := exists_lipschitzOnWith_chartField (A := A) (π := snπ p) hgr.map_zero hL
    hLf hr₁R
  have hred : Unstable (chartField A f h (snι q) (snπ p)) 0 :=
    unstable_of_quadratic_isLittleO (Metric.closedBall_mem_nhds 0 hr₁0) hLg ha hg
  rw [← hFf]
  exact unstable_of_unstable_chartField hP hgr hL hc hf1 hρ hinv hred

end powerlib.Dynamics.CenterManifold
