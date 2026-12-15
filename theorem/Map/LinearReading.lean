import theorem.Map.Linearization
import theorem.Family.Basic

/-! # Linear maps: the attractive sentences are Schur stability (foundation)

The discrete counterpart of the linear hub of the flow semantics (`Linear.holds_iff_isHurwitz`,
`Family.IsLinear.den_hurwitz`): for the linear map of a real square matrix `Φ`, every attractive
sentence and sampled contraction holds at the origin exactly when `Φ` is Schur stable, whatever
the step length. A Schur matrix gives a global geometric estimate, which gives every one of these
sentences (`Map.GloballyExponentiallyStable.holdsMap`, `theorem/Map/Basic.lean`); conversely each
of them gives local asymptotic stability, which for a linear map makes every orbit converge (scale
the initial state into the basin), and convergence of every orbit is Schur stability
(`LTI.asymptoticallyStable_iff_schurStable`). Lyapunov stability of a linear map bounds its
orbits (scale the initial state into the stability ball), so one eigenvalue outside the closed
unit disk gives instability: the discrete counterpart of `Linear.unstable_of_eigenvalue`; for a
nonlinear map a discrete Lyapunov (Stein) certificate gives the same from the Jacobian.
Scaffold: the `discrete-reading` hypothesis of `theorem/LTI/ExactSampling.agda` and
`theorem/Averaging/SwitchedAveraging.agda`.

Scope. Maps `F : ℝⁿ → ℝⁿ` on `ℝⁿ = EuclideanSpace ℝ (Fin n)`, read by the map semantics
`theorem/Map/Defs.lean`; the linear map of a matrix is `Linear.op Φ`
(`theorem/Map/Linearization.lean`); Schur stability is `LTI.SchurStable`
(`theorem/LTI/Discrete.lean`); families of autonomous maps (`Family.IsAutonomousMap`). No model.

Source: the map semantics (`theorem/Map/Defs.lean`, `theorem/Map/Basic.lean`), the linearization
of maps (`theorem/Map/Linearization.lean`: `globallyExponentiallyStable_of_schurStable`,
`locallyExponentiallyStable_of_pow_norm_lt_one`), the discrete converse
`LTI.asymptoticallyStable_iff_schurStable` (`theorem/LTI/Discrete.lean`) and the real and
imaginary parts of a complex eigenpair (LeanForControl `matrixMulVec_re_smul_eigenpair`); work-sync
`theory/T-numerical-integration.md` §2.7 (the recursion `x_{k+1} = R(hA) x_k` as the discrete
semantics).

Results.
* Linear maps: `Map.tendsto_iterate_of_localAsymptoticStable` (local asymptotic stability of a
  continuous linear map at the origin makes every orbit converge);
  `Map.decay_zero_of_lyapunovStable` (Lyapunov stability of a continuous linear map at the origin
  bounds every orbit by a multiple of its initial norm: `Map.Decay` at the rate zero);
  `Map.unstable_op_of_eigenvalue`: a complex eigenvalue `μ` of `Φ` with `1 < ‖μ‖` gives
  `Map.Unstable (Linear.op Φ) 0`; `Map.schurStable_of_localAsymptoticStable`,
  `Map.schurStable_of_sampledContraction`; `Map.holdsMap_op_iff_schurStable` (main):
  `P.holdsMap T (Linear.op Φ) 0 ↔ LTI.SchurStable Φ` for every attractive sentence and sampled
  contraction and every step length `T`.
* Nonlinear maps, one expanding eigenvalue: `Map.bilin_eq_zero_on_genEigenspaces_of_mul`,
  `Map.bilin_eq_zero_of_no_mul_resonance` (a bilinear form with `B(T x, T y) = c B(x, y)`
  vanishes when no product of two eigenvalues of `T` equals `c`, the multiplicative counterpart
  of LeanForControl's `MatrixAlgebra.bilinear_eq_zero_of_no_resonance`); `Map.steinOp`,
  `Map.steinOp_injective`, `Map.dotProduct_mulVec_conj`, `Map.mulVec_re_im`,
  `Map.exists_stein_in_interval` (for `0 ≤ b < c` a rate `a ∈ (b, c)` and a symmetric `H` with
  `Dᵀ H D − a² H = I`), `Map.exists_stein_certificate` (a real `D` with a complex eigenvalue
  `|μ| > 1` has `a > 1`, a symmetric `H` and `w` with `Dᵀ H D − a² H = I`, `wᵀ H w > 0`);
  `Map.unstable_of_eigenvalue` (a map differentiable at a fixed point whose Jacobian has one
  complex eigenvalue `|μ| > 1` is unstable; no spectral splitting);
  `Map.unstable_of_inverse_schurStable` (a Jacobian with a Schur stable left inverse, `n > 0`).
  `Map.unstable_op_of_eigenvalue` is the linear case.
* Families: `Family.IsAutonomousMap.den_schurStable`: in a family of linear maps the attractive
  sentences and sampled contraction denote the members with a Schur matrix (the discrete
  counterpart of `Family.IsLinear.den_hurwitz`).

Family and connection conclusions.
* None: generic laws of families of linear maps; the families of
  `theorem/LTI/ExactSampling.lean` and `theorem/Averaging/SwitchedFamily.lean` use them in their
  connection statements.
-/

noncomputable section

namespace powerlib

open Filter Topology Matrix

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

namespace Map

/-! ## Linear maps -/

/-- The iterates of a continuous linear map commute with scalar multiplication. -/
@[tmio T, powerlib_foundation] private theorem iterate_smul (L : ℝⁿ →L[ℝ] ℝⁿ) (c : ℝ) (y : ℝⁿ) (k : ℕ) :
    (⇑L)^[k] (c • y) = c • (⇑L)^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

/-- Local asymptotic stability of a continuous linear map at the origin makes every orbit converge
to the origin: a scaled copy of the initial state lies in the basin. -/
@[tmio T, powerlib_foundation] theorem tendsto_iterate_of_localAsymptoticStable {L : ℝⁿ →L[ℝ] ℝⁿ}
    (h : LocalAsymptoticStable L 0) (y : ℝⁿ) :
    Tendsto (fun k : ℕ => (⇑L)^[k] y) atTop (𝓝 0) := by
  obtain ⟨-, c, hc, hconv⟩ := h
  set s : ℝ := c / (‖y‖ + 1) with hs
  have hy1 : 0 < ‖y‖ + 1 := by positivity
  have hs0 : 0 < s := div_pos hc hy1
  have hsy : ‖s • y - 0‖ < c := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg hs0.le, hs, div_mul_eq_mul_div,
      div_lt_iff₀ hy1]
    nlinarith [norm_nonneg y]
  have ht := (hconv (s • y) hsy).const_smul s⁻¹
  rw [smul_zero] at ht
  refine ht.congr fun k => ?_
  rw [iterate_smul, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]

/-- Lyapunov stability of a continuous linear map at the origin bounds every orbit by a fixed
multiple of its initial norm (decay at the rate zero): a scaled copy of the initial state lies in
the ball that stays within distance one. -/
@[tmio T, powerlib_foundation] theorem decay_zero_of_lyapunovStable {L : ℝⁿ →L[ℝ] ℝⁿ}
    (h : LyapunovStable L 0) : Decay L 0 0 := by
  obtain ⟨δ, hδ, hb⟩ := h 1 one_pos
  refine ⟨2 / δ, fun y k => ?_⟩
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one, sub_zero, sub_zero]
  rcases eq_or_ne y 0 with rfl | hy
  · rw [Function.iterate_fixed (map_zero L), norm_zero, mul_zero]
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set c : ℝ := δ / (2 * ‖y‖) with hc
  have hc0 : 0 < c := by positivity
  have hcy : ‖c • y - 0‖ < δ := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg hc0.le, hc]
    field_simp
    linarith
  have h1 := hb (c • y) hcy k
  rw [iterate_smul, sub_zero, norm_smul, Real.norm_of_nonneg hc0.le, hc, div_mul_eq_mul_div,
    div_lt_one (by positivity)] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith

section SteinCertificate

open Set Function
open scoped Matrix.Norms.Operator RealInnerProductSpace

/-! ## A multiplicative no-resonance lemma -/

section Resonance

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A bilinear form with `B(T x, T y) = c B(x, y)` vanishes on a pair of generalized eigenspaces
of `T` whose eigenvalues satisfy `ξ ν ≠ c` (induction on the sum of the orders). -/
@[tmio T, powerlib_foundation] theorem bilin_eq_zero_on_genEigenspaces_of_mul
    (T : Module.End ℂ V) (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (c ξ ν : ℂ)
    (hB : ∀ x y, B (T x) (T y) = c * B x y) (hres : ξ * ν ≠ c) :
    ∀ (k l : ℕ) (x y : V), x ∈ T.genEigenspace ξ k → y ∈ T.genEigenspace ν l → B x y = 0 := by
  intro k l
  induction hsum : k + l using Nat.strong_induction_on generalizing k l with
  | h s ih =>
      intro x y hx hy
      rcases k with _ | k
      · have hx' : x ∈ T.genEigenspace ξ (0 : ℕ∞) := by simpa using hx
        rw [Module.End.mem_genEigenspace_zero] at hx'
        subst hx'
        simp
      rcases l with _ | l
      · have hy' : y ∈ T.genEigenspace ν (0 : ℕ∞) := by simpa using hy
        rw [Module.End.mem_genEigenspace_zero] at hy'
        subst hy'
        simp
      set Nx := (T - ξ • (1 : Module.End ℂ V)) x with hNx
      set Ny := (T - ν • (1 : Module.End ℂ V)) y with hNy
      have hxN : Nx ∈ T.genEigenspace ξ k := by
        rw [Module.End.mem_genEigenspace_nat] at hx ⊢
        simpa only [Nx, LinearMap.mem_ker, pow_succ, Module.End.mul_apply] using hx
      have hyN : Ny ∈ T.genEigenspace ν l := by
        rw [Module.End.mem_genEigenspace_nat] at hy ⊢
        simpa only [Ny, LinearMap.mem_ker, pow_succ, Module.End.mul_apply] using hy
      have h1 : B Nx Ny = 0 := ih (k + l) (by omega) k l rfl Nx Ny hxN hyN
      have h2 : B Nx y = 0 := ih (k + (l + 1)) (by omega) k (l + 1) rfl Nx y hxN hy
      have h3 : B x Ny = 0 := ih ((k + 1) + l) (by omega) (k + 1) l rfl x Ny hx hyN
      have hrec := hB x y
      have hTx : T x = Nx + ξ • x := by simp [Nx]
      have hTy : T y = Ny + ν • y := by simp [Ny]
      rw [hTx, hTy] at hrec
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h1,
        h2, h3] at hrec
      have : (ξ * ν - c) * B x y = 0 := by linear_combination hrec
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hres)

/-- A bilinear form with `B(T x, T y) = c B(x, y)` on a finite-dimensional complex space vanishes
when no product of two eigenvalues of `T` equals `c`. -/
@[tmio T, powerlib_foundation] theorem bilin_eq_zero_of_no_mul_resonance [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (c : ℂ)
    (hB : ∀ x y, B (T x) (T y) = c * B x y)
    (hres : ∀ ξ ν, T.HasEigenvalue ξ → T.HasEigenvalue ν → ξ * ν ≠ c) : B = 0 := by
  apply LinearMap.ext
  intro x
  change B x = 0
  rw [← LinearMap.mem_ker]
  have hxall : (⊤ : Submodule ℂ V) ≤ LinearMap.ker B := by
    rw [← T.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun ξ x hx => ?_
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro y
    have hyall : (⊤ : Submodule ℂ V) ≤ LinearMap.ker (B x) := by
      rw [← T.iSup_maxGenEigenspace_eq_top]
      refine iSup_le fun ν y hy => ?_
      rw [LinearMap.mem_ker]
      by_cases hx0 : x = 0
      · simp [hx0]
      by_cases hy0 : y = 0
      · simp [hy0]
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace T ξ x).mp hx
      obtain ⟨l, hl⟩ := (Module.End.mem_maxGenEigenspace T ν y).mp hy
      exact bilin_eq_zero_on_genEigenspaces_of_mul T B c ξ ν hB
        (hres ξ ν (MatrixAlgebra.hasEigenvalue_of_mem_maxGenEigenspace_ne_zero T hx hx0)
          (MatrixAlgebra.hasEigenvalue_of_mem_maxGenEigenspace_ne_zero T hy hy0))
        k l x y (Module.End.mem_genEigenspace_nat.mpr hk) (Module.End.mem_genEigenspace_nat.mpr hl)
    exact LinearMap.mem_ker.mp (hyall Submodule.mem_top)
  exact hxall Submodule.mem_top

end Resonance

/-! ## The discrete Lyapunov (Stein) certificate of an expanding multiplier -/

section Stein

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The Stein operator `H ↦ Dᵀ H D − c H`. -/
def steinOp (D : Matrix X X ℝ) (c : ℝ) : Matrix X X ℝ →ₗ[ℝ] Matrix X X ℝ where
  toFun H := Dᵀ * H * D - c • H
  map_add' H K := by simp only [Matrix.mul_add, Matrix.add_mul, smul_add]; abel
  map_smul' r H := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub, smul_comm r c]

omit [DecidableEq X] in
/-- `(D u)ᵀ H (D v) = uᵀ (Dᵀ H D) v`. -/
@[tmio T, powerlib_foundation] theorem dotProduct_mulVec_conj {R : Type*} [CommRing R]
    (D H : Matrix X X R) (u v : X → R) :
    (D *ᵥ u) ⬝ᵥ (H *ᵥ (D *ᵥ v)) = u ⬝ᵥ ((Dᵀ * H * D) *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u Dᵀ,
    Matrix.vecMul_transpose]

/-- The Stein operator is injective when no product of two eigenvalues of `D` equals `c`. -/
@[tmio T, powerlib_foundation] theorem steinOp_injective (D : Matrix X X ℝ) (c : ℝ)
    (hres : ∀ ξ ν, Module.End.HasEigenvalue (D.map (algebraMap ℝ ℂ)).mulVecLin ξ →
      Module.End.HasEigenvalue (D.map (algebraMap ℝ ℂ)).mulVecLin ν → ξ * ν ≠ (c : ℂ)) :
    Function.Injective (steinOp D c) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro H hH
  set DC : Matrix X X ℂ := D.map (algebraMap ℝ ℂ) with hDC
  set HC : Matrix X X ℂ := H.map (algebraMap ℝ ℂ) with hHC
  have hreal : Dᵀ * H * D = c • H := sub_eq_zero.mp hH
  have hcomplex : DCᵀ * HC * DC = (c : ℂ) • HC := by
    have := congrArg (fun M : Matrix X X ℝ => M.map (algebraMap ℝ ℂ)) hreal
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map] at this
    rw [this]
    ext i j
    simp [HC]
  set B : (X → ℂ) →ₗ[ℂ] (X → ℂ) →ₗ[ℂ] ℂ := Matrix.toBilin' HC with hB
  have hBT : ∀ x y, B (DC.mulVecLin x) (DC.mulVecLin y) = (c : ℂ) * B x y := by
    intro x y
    simp only [hB, Matrix.mulVecLin_apply, Matrix.toBilin'_apply']
    rw [dotProduct_mulVec_conj, hcomplex, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hB0 : B = 0 := bilin_eq_zero_of_no_mul_resonance _ B _ hBT hres
  have hHC0 : HC = 0 := Matrix.toBilin'.injective (by rw [← hB, hB0, map_zero])
  have h0 : H.map (algebraMap ℝ ℂ) = (0 : Matrix X X ℝ).map (algebraMap ℝ ℂ) := by
    rw [← hHC, hHC0, Matrix.map_zero _ (map_zero _)]
  exact Matrix.map_injective Complex.ofReal_injective h0

omit [DecidableEq X] in
/-- A real matrix commutes with the real and imaginary parts of a complex vector. -/
@[tmio T, powerlib_foundation] theorem mulVec_re_im (D : Matrix X X ℝ) (z : X → ℂ) :
    D *ᵥ (fun i => (z i).re) = (fun i => ((D.map (algebraMap ℝ ℂ) *ᵥ z) i).re) ∧
      D *ᵥ (fun i => (z i).im) = (fun i => ((D.map (algebraMap ℝ ℂ) *ᵥ z) i).im) := by
  constructor <;> funext i <;> simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum]

/-- **Stein certificate with the rate in a prescribed interval.** For a real matrix `D` and
`0 ≤ b < c` there are `a ∈ (b, c)` and a symmetric `H` with `Dᵀ H D − a² H = I`: `a` avoids the
finitely many values `√(Re(ξν))` over pairs of eigenvalues, so the Stein operator is invertible
(`steinOp_injective`), and symmetry follows from uniqueness. -/
@[tmio T, powerlib_foundation] theorem exists_stein_in_interval (D : Matrix X X ℝ) {b c : ℝ}
    (hb : 0 ≤ b) (hbc : b < c) :
    ∃ (a : ℝ) (H : Matrix X X ℝ), b < a ∧ a < c ∧ Hᵀ = H ∧ Dᵀ * H * D - a ^ 2 • H = 1 := by
  set T : Module.End ℂ (X → ℂ) := (D.map (algebraMap ℝ ℂ)).mulVecLin with hTdef
  set S : Set ℝ := (fun z : ℂ × ℂ => Real.sqrt ((z.1 * z.2).re)) ''
    (spectrum ℂ T ×ˢ spectrum ℂ T) with hSdef
  have hS : S.Finite := (T.finite_spectrum.prod T.finite_spectrum).image _
  obtain ⟨a, ⟨hba, hac⟩, haS⟩ := (Set.Ioo_infinite hbc).exists_notMem_finite hS
  have hres : ∀ ξ ν, T.HasEigenvalue ξ → T.HasEigenvalue ν → ξ * ν ≠ ((a ^ 2 : ℝ) : ℂ) := by
    intro ξ ν hξ hν heq
    apply haS
    refine ⟨(ξ, ν), ⟨hξ.mem_spectrum, hν.mem_spectrum⟩, ?_⟩
    show Real.sqrt ((ξ * ν).re) = a
    rw [heq, Complex.ofReal_re, Real.sqrt_sq (by linarith)]
  have hinj := steinOp_injective D (a ^ 2) hres
  obtain ⟨H, hH⟩ := LinearMap.injective_iff_surjective.mp hinj 1
  have hst : Dᵀ * H * D - a ^ 2 • H = 1 := hH
  have hHt : steinOp D (a ^ 2) Hᵀ = 1 := by
    have h := congrArg Matrix.transpose hst
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one] at h
    show Dᵀ * Hᵀ * D - a ^ 2 • Hᵀ = 1
    rw [← h, Matrix.mul_assoc]
  exact ⟨a, H, hba, hac, hinj (hHt.trans hH.symm), hst⟩

/-- **Discrete Lyapunov (Stein) certificate of an expanding multiplier.** A real matrix `D` with a
complex eigenvalue `|μ| > 1` admits `a > 1`, a symmetric `H` and a direction `w` with
`Dᵀ H D − a² H = I` and `wᵀ H w > 0`: along `e ↦ D e` the form `V(e) = eᵀ H e` obeys
`V(D e) = a² V(e) + |e|²`. The factor `a ∈ (1, |μ|)` and `H` come from
`exists_stein_in_interval`, and the real or imaginary part of an eigenvector of `μ` gives `w`. -/
@[tmio T, powerlib_foundation] theorem exists_stein_certificate (D : Matrix X X ℝ) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (D.map (algebraMap ℝ ℂ))) (h1 : 1 < ‖μ‖) :
    ∃ (a : ℝ) (H : Matrix X X ℝ) (w : X → ℝ), 1 < a ∧ Hᵀ = H ∧
      Dᵀ * H * D - a ^ 2 • H = 1 ∧ 0 < w ⬝ᵥ (H *ᵥ w) := by
  obtain ⟨v, hv, hDv⟩ := LTI.mem_spectrum_iff_exists_eigvec.1 hμ
  obtain ⟨a, H, ha1, haμ, hsym, hst⟩ := exists_stein_in_interval D zero_le_one h1
  set q : (X → ℝ) → ℝ := fun z => z ⬝ᵥ (H *ᵥ z) with hqdef
  have hq : ∀ z, q (D *ᵥ z) = a ^ 2 * q z + z ⬝ᵥ z := by
    intro z
    simp only [hqdef]
    rw [dotProduct_mulVec_conj, show Dᵀ * H * D = a ^ 2 • H + 1 by rw [← hst]; abel,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  have hsymm : ∀ u z : X → ℝ, u ⬝ᵥ (H *ᵥ z) = z ⬝ᵥ (H *ᵥ u) := by
    intro u z
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
  set x : X → ℝ := fun i => (v i).re with hx
  set y : X → ℝ := fun i => (v i).im with hy
  have hDx : D *ᵥ x = μ.re • x - μ.im • y := by
    rw [(mulVec_re_im D v).1, hDv]; funext i; simp [x, y, Complex.mul_re]
  have hDy : D *ᵥ y = μ.im • x + μ.re • y := by
    rw [(mulVec_re_im D v).2, hDv]; funext i; simp [x, y, Complex.mul_im]; ring
  have hrot : q (μ.re • x - μ.im • y) + q (μ.im • x + μ.re • y) =
      (μ.re ^ 2 + μ.im ^ 2) * (q x + q y) := by
    simp only [hqdef, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul]
    rw [hsymm y x]; ring
  have hnorm : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hpos : 0 < x ⬝ᵥ x + y ⬝ᵥ y := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hsum : x ⬝ᵥ x + y ⬝ᵥ y = ∑ j, Complex.normSq (v j) := by
      simp only [x, y, dotProduct, ← Finset.sum_add_distrib, Complex.normSq_apply]
    rw [hsum]
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hi)
      (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i))
  have hsum : (‖μ‖ ^ 2 - a ^ 2) * (q x + q y) = x ⬝ᵥ x + y ⬝ᵥ y := by
    have h1 := hq x
    have h2 := hq y
    rw [hDx] at h1
    rw [hDy] at h2
    linear_combination (q x + q y) * hnorm - hrot + h1 + h2
  have hgap : 0 < ‖μ‖ ^ 2 - a ^ 2 := by nlinarith
  have hqpos : 0 < q x + q y := by
    by_contra hc
    push Not at hc
    nlinarith
  rcases lt_or_ge 0 (q x) with hqx | hqx
  · exact ⟨a, H, x, ha1, hsym, hst, hqx⟩
  · exact ⟨a, H, y, ha1, hsym, hst, by linarith⟩

end Stein

/-! ## One expanding eigenvalue gives instability -/

/-- **A map is unstable at a fixed point whose Jacobian has one eigenvalue outside the unit
circle.** `F` is differentiable at the fixed point `x` with Jacobian matrix `A`, and `A` has a
complex eigenvalue `|μ| > 1`. With the Stein certificate of `A`
(`exists_stein_certificate`), `V(e) = ⟨e, H e⟩` grows at least by `a² > 1` per step on
a small ball, while `V ≤ ‖H‖ ‖e‖²`. No spectral splitting and no smoothness beyond
differentiability at `x` is used. -/
@[tmio T, powerlib_foundation] theorem unstable_of_eigenvalue {F : ℝⁿ → ℝⁿ}
    {A : Matrix (Fin n) (Fin n) ℝ} {x : ℝⁿ} (hF : HasFDerivAt F (Linear.op A) x) (hx : F x = x)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) (h1 : 1 < ‖μ‖) : Unstable F x := by
  obtain ⟨a, H, w, ha, hHs, hst, hw⟩ := exists_stein_certificate A hμ h1
  set V : ℝⁿ → ℝ := fun z => ⟪z, Linear.op H z⟫ with hV
  set h := ‖Linear.op H‖ with hh
  set d := ‖Linear.op A‖ with hd
  have hB : ∀ u v : ℝⁿ, |⟪u, Linear.op H v⟫| ≤ h * ‖u‖ * ‖v‖ := fun u v => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖u‖ * ‖Linear.op H v‖ ≤ ‖u‖ * (h * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((Linear.op H).le_opNorm v) (norm_nonneg _)
      _ = h * ‖u‖ * ‖v‖ := by ring
  have hVA : ∀ z : ℝⁿ, V (Linear.op A z) = a ^ 2 * V z + ‖z‖ ^ 2 := fun z => by
    simp only [hV, Matrix.inner_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
    rw [dotProduct_mulVec_conj, show Aᵀ * H * A = a ^ 2 • H + 1 by rw [← hst]; abel,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp
  set c : ℝ := min 1 (1 / (h * (2 * d + 1) + 1)) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcb : h * (2 * d + 1) * c ≤ 1 := by
    have h2 : c ≤ 1 / (h * (2 * d + 1) + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith [hc0]
  have hstep : ∀ e r : ℝⁿ, ‖r‖ ≤ c * ‖e‖ → a ^ 2 * V e ≤ V (Linear.op A e + r) := by
    intro e r hr
    have hexp : V (Linear.op A e + r) = V (Linear.op A e) + (⟪Linear.op A e, Linear.op H r⟫ +
        ⟪r, Linear.op H (Linear.op A e)⟫ + ⟪r, Linear.op H r⟫) := by
      simp only [hV, map_add, inner_add_left, inner_add_right]; ring
    have hAe : ‖Linear.op A e‖ ≤ d * ‖e‖ := (Linear.op A).le_opNorm e
    have h1' := hB (Linear.op A e) r
    have h2' := hB r (Linear.op A e)
    have h3' := hB r r
    have he0 := norm_nonneg e
    have hcross : |⟪Linear.op A e, Linear.op H r⟫| + |⟪r, Linear.op H (Linear.op A e)⟫| +
        |⟪r, Linear.op H r⟫| ≤ ‖e‖ ^ 2 := by
      calc _ ≤ h * ‖Linear.op A e‖ * ‖r‖ + h * ‖r‖ * ‖Linear.op A e‖ + h * ‖r‖ * ‖r‖ := by
            linarith
        _ ≤ h * (d * ‖e‖) * (c * ‖e‖) + h * (c * ‖e‖) * (d * ‖e‖) +
            h * (c * ‖e‖) * (c * ‖e‖) := by gcongr
        _ = h * (2 * d + c) * c * ‖e‖ ^ 2 := by ring
        _ ≤ h * (2 * d + 1) * c * ‖e‖ ^ 2 := by gcongr
        _ ≤ 1 * ‖e‖ ^ 2 := by gcongr
        _ = ‖e‖ ^ 2 := one_mul _
    have n1 := neg_abs_le (⟪Linear.op A e, Linear.op H r⟫)
    have n2 := neg_abs_le (⟪r, Linear.op H (Linear.op A e)⟫)
    have n3 := neg_abs_le (⟪r, Linear.op H r⟫)
    rw [hexp, hVA]
    linarith
  obtain ⟨r0, hr0, hball⟩ := Metric.eventually_nhds_iff.mp (hF.isLittleO.def hc0)
  intro hstab
  obtain ⟨δ, hδ, hb⟩ := hstab r0 hr0
  set w' : ℝⁿ := WithLp.toLp 2 w with hw'
  have hVw : 0 < V w' := by
    simp only [hV, hw', Matrix.inner_toEuclideanCLM]
    simpa using hw
  have hwne : w' ≠ 0 := by rintro h0; rw [h0] at hVw; simp [hV] at hVw
  have hwpos : 0 < ‖w'‖ := norm_pos_iff.mpr hwne
  set θ := δ / (2 * ‖w'‖) with hθ
  have hθ0 : 0 < θ := by positivity
  set y := x + θ • w' with hy
  have hy0 : ‖y - x‖ < δ := by
    rw [hy, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ0.le, hθ]
    field_simp
    linarith
  have hin : ∀ k, ‖F^[k] y - x‖ < r0 := hb y hy0
  have hgrow : ∀ k : ℕ, (a ^ 2) ^ k * V (y - x) ≤ V (F^[k] y - x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      set e := F^[k] y - x with he
      have hr := hball (show dist (F^[k] y) x < r0 by rw [dist_eq_norm]; exact hin k)
      rw [hx] at hr
      have heq : F (F^[k] y) - x = Linear.op A e + (F (F^[k] y) - x - Linear.op A e) := by abel
      rw [heq]
      calc (a ^ 2) ^ (k + 1) * V (y - x) = a ^ 2 * ((a ^ 2) ^ k * V (y - x)) := by ring
        _ ≤ a ^ 2 * V e := by gcongr
        _ ≤ _ := hstep e _ hr
  have hV0 : 0 < V (y - x) := by
    rw [hy, add_sub_cancel_left]
    simp only [hV, map_smul, inner_smul_left, inner_smul_right]
    simp only [hV] at hVw
    simp only [conj_trivial]
    exact mul_pos hθ0 (mul_pos hθ0 hVw)
  have hVle : ∀ z : ℝⁿ, V z ≤ h * ‖z‖ ^ 2 := fun z =>
    (le_abs_self _).trans ((hB z z).trans_eq (by ring))
  have ha2 : 1 < a ^ 2 := by nlinarith
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt ha2).eventually_gt_atTop
    (h * r0 ^ 2 / V (y - x))).exists
  rw [div_lt_iff₀ hV0] at hk
  have h1 := hgrow k
  have h2 := hVle (F^[k] y - x)
  have h3 : ‖F^[k] y - x‖ ^ 2 ≤ r0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hin k).le 2
  have hh0 : 0 ≤ h := norm_nonneg _
  nlinarith

/-- **Repelling fixed points.** A map with a fixed point `x`, differentiable at `x` with a Jacobian
matrix `A` that has a Schur stable left inverse `B` (every eigenvalue of `A` outside the closed unit
disk), is unstable at `x` (`n > 0`): an eigenvalue `μ` of `A` has `μ⁻¹` an eigenvalue of `B`, so
`|μ| > 1` (`unstable_of_eigenvalue`). -/
@[tmio T, powerlib_foundation] theorem unstable_of_inverse_schurStable {F : ℝⁿ → ℝⁿ}
    {A B : Matrix (Fin n) (Fin n) ℝ} {x : ℝⁿ} (hF : HasFDerivAt F (Linear.op A) x) (hx : F x = x)
    (hBA : B * A = 1) (hB : LTI.SchurStable B) (hn : 0 < n) : Unstable F x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (A.map (algebraMap ℝ ℂ)).mulVecLin
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hAv : A.map (algebraMap ℝ ℂ) *ᵥ v = μ • v := hv.apply_eq_smul
  have hv0 : v ≠ 0 := hv.2
  have hBA' : B.map (algebraMap ℝ ℂ) * A.map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero _) (map_one _)]
  have hv' : μ • (B.map (algebraMap ℝ ℂ) *ᵥ v) = v := by
    rw [← Matrix.mulVec_smul, ← hAv, Matrix.mulVec_mulVec, hBA', Matrix.one_mulVec]
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hv'
    exact hv0 hv'.symm
  have hBv : B.map (algebraMap ℝ ℂ) *ᵥ v = μ⁻¹ • v := (eq_inv_smul_iff₀ hμ0).2 hv'
  have h1 : 1 < ‖μ‖ := by
    have h := hB μ⁻¹ v hv0 hBv
    rwa [norm_inv, inv_lt_one₀ (norm_pos_iff.2 hμ0)] at h
  exact unstable_of_eigenvalue hF hx (LTI.mem_spectrum_iff_exists_eigvec.2 ⟨v, hv0, hAv⟩) h1

end SteinCertificate

/-- **Instability from one eigenvalue.** The linear map of a real square matrix with a complex
eigenvalue outside the closed unit disk is unstable at the origin (`unstable_of_eigenvalue` for
the linear map, its own derivative). -/
@[tmio T, powerlib_foundation] theorem unstable_op_of_eigenvalue {Φ : Matrix (Fin n) (Fin n) ℝ}
    {μ : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0) (heig : Φ.map (algebraMap ℝ ℂ) *ᵥ v = μ • v)
    (hμ : 1 < ‖μ‖) : Unstable (Linear.op Φ) 0 :=
  unstable_of_eigenvalue (Linear.op Φ).hasFDerivAt (map_zero _)
    (LTI.mem_spectrum_iff_exists_eigvec.2 ⟨v, hv, heig⟩) hμ

/-- Convergence of every orbit of the linear map of `Φ` is Schur stability of `Φ`. -/
@[tmio T, powerlib_foundation] private theorem schurStable_of_tendsto {Φ : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ y : ℝⁿ, Tendsto (fun k : ℕ => (⇑(Linear.op Φ))^[k] y) atTop (𝓝 0)) :
    LTI.SchurStable Φ := by
  refine (LTI.asymptoticallyStable_iff_schurStable Φ).mp fun x hx => ?_
  have hxk : ∀ k, x k = WithLp.ofLp ((⇑(Linear.op Φ))^[k] (WithLp.toLp 2 (x 0))) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hx k, Function.iterate_succ_apply', ofLp_toEuclideanCLM, ← ih]
  have ht := ((PiLp.continuous_ofLp 2 _).tendsto 0).comp (h (WithLp.toLp 2 (x 0)))
  refine ht.congr' (Eventually.of_forall fun k => ?_) |>.trans_eq ?_
  · exact (hxk k).symm
  · rfl

/-- Local asymptotic stability of the linear map of `Φ` at the origin is Schur stability. -/
@[tmio T, powerlib_foundation] theorem schurStable_of_localAsymptoticStable
    {Φ : Matrix (Fin n) (Fin n) ℝ} (h : LocalAsymptoticStable (Linear.op Φ) 0) :
    LTI.SchurStable Φ :=
  schurStable_of_tendsto (tendsto_iterate_of_localAsymptoticStable h)

/-- Sampled contraction of the linear map of `Φ` at the origin is Schur stability: the contracting
block is a power of operator norm below one. -/
@[tmio T, powerlib_foundation] theorem schurStable_of_sampledContraction {Φ : Matrix (Fin n) (Fin n) ℝ}
    (h : SampledContraction (Linear.op Φ) 0) : LTI.SchurStable Φ := by
  obtain ⟨k, hk, c, hc, hb⟩ := h
  have hnorm : ‖Linear.op Φ ^ k‖ ≤ max c 0 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right c 0) fun y => ?_
    have := hb y
    rw [sub_zero, sub_zero, ← FunLike.coe_pow_eq_iterate] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (norm_nonneg y))
  have hles := locallyExponentiallyStable_of_pow_norm_lt_one (Linear.op Φ).hasFDerivAt
    (map_zero _) hk (hnorm.trans_lt (max_lt hc one_pos))
  exact schurStable_of_localAsymptoticStable hles.localAsymptoticStable

/-- **The linear reading of the map semantics.** For the linear map of a real square matrix `Φ`,
every attractive sentence and sampled contraction holds at the origin, with any step length,
exactly when `Φ` is Schur stable. -/
@[tmio T, powerlib_foundation] theorem holdsMap_op_iff_schurStable {Φ : Matrix (Fin n) (Fin n) ℝ}
    {P : Flow.Property} (hP : P.Attractive ∨ P = .contractive) (T : ℝ) :
    P.holdsMap T (Linear.op Φ) 0 ↔ LTI.SchurStable Φ := by
  refine ⟨fun h => ?_, fun h => (globallyExponentiallyStable_of_schurStable h).holdsMap hP T⟩
  rcases hP with hP | rfl
  · exact schurStable_of_localAsymptoticStable
      (Flow.Property.localAsymptoticStable_of_holdsMap hP h)
  · exact schurStable_of_sampledContraction h

end Map

/-! ## Families of linear maps -/

namespace Family

variable {X Q : Type*}

/-- In a family of linear maps, the attractive sentences and sampled contraction denote the
members with a Schur matrix, whatever their step lengths (the discrete counterpart of
`Family.IsLinear.den_hurwitz`). -/
@[tmio TM, powerlib_foundation] theorem IsAutonomousMap.den_schurStable {F : Family X Q n 0}
    {period : X → ℝ} {Φ : X → Matrix (Fin n) (Fin n) ℝ}
    (hF : F.IsAutonomousMap period fun x => Linear.op (Φ x)) {P : Flow.Property}
    (hP : P.Attractive ∨ P = .contractive) :
    connection% (F.den (.flow P) = {x | LTI.SchurStable (Φ x)}) := by
  unfold powerlib.TMIO.Statement
  ext x
  rw [(connection_proof% hF.mem_den_flow), Set.mem_ofPred_eq]
  exact Map.holdsMap_op_iff_schurStable hP _

end Family

end powerlib
