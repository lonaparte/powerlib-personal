import theorem.Periodic.Transition

/-! # A periodic orbit of an autonomous system has the Floquet multiplier `1`

The velocity of a non-constant periodic orbit is an eigenvector of its monodromy matrix with
eigenvalue `1` (the trivial Floquet multiplier).

Scope.
* Autonomous ODE `ẋ = f(x)` on `ℝ^X` (`X → ℝ`, sup norm), `f` of class `C¹` (globally),
  continuous time. `x_p` is a global solution with period `T > 0` (`x_p(t + T) = x_p(t)`).
* The variational (first-variation) equation along `x_p` is `ẏ = A(t) y` with
  `A(t) = Df(x_p(t))` written as a matrix (`variationalMatrix`, the autonomous case of the matrix
  `jacobianAlong G x` of `D_xG(t, x(t))` along a curve); it is continuous and
  `T`-periodic, so its transition and monodromy matrices are those of `Periodic/Transition.lean`.

Source: work-sync projects/basin-guard/notes/concepts/guard-object.md (trivial multiplier of an
autonomous periodic orbit); projects/vsc-parametric-oscillation/references/
gfm-driven-gfl-parametric-resonance/notes/concepts/coupled-parametric-resonance.md §2
(`Φ' = JΦ`, `Φ(0) = I`).

Results.
* `jacobianAlong`, `jacobianAlong_mulVec`, `continuous_jacobianAlong` — the matrix
  `A(t) = D_xG(t, x(t))` along a curve; `variationalMatrix` (`jacobianAlong` of a constant field,
  `jacobianAlong_const`), `variationalMatrix_apply`, `variationalMatrix_mulVec`.
* `variationalMatrix_continuous`, `variationalMatrix_periodic` — the hypotheses of the Floquet
  theory hold for `A(t)`.
* `velocity_solves_variational` — the velocity `y(t) = ẋ_p(t) = f(x_p(t))` solves the
  variational equation (chain rule).
* `monodromy_mulVec_velocity` — `Φ(T, 0) f(x_p(0)) = f(x_p(0))`.
* `one_mem_spectrum_monodromy` — if the orbit is not an equilibrium (`f(x_p(0)) ≠ 0`), `1` is a
  Floquet multiplier (an eigenvalue of the complexified monodromy matrix). Its consequence for the
  centre-manifold reduction at `+1` (reduced map the identity, Lyapunov stable, never
  asymptotically stable) is `FoldOrbit.autonomous_trivial_multiplier`; orbital asymptotic
  stability with asymptotic phase when the other multipliers lie inside the unit circle
  (Andronov–Witt) is `AndronovWittRate.andronov_witt_of_multipliers`.
-/

noncomputable section
namespace powerlib.Periodic

open Set Matrix Function
open scoped Matrix.Norms.Operator

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The variational matrix `A(t) = D_xG(t, x(t))` of `ẋ = G(t, x)` along a curve `x`. -/
def jacobianAlong (G : ℝ → (X → ℝ) → X → ℝ) (x : ℝ → X → ℝ) (t : ℝ) : Matrix X X ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (G t) (x t) : (X → ℝ) →ₗ[ℝ] X → ℝ)

@[tmio T, powerlib_foundation] theorem jacobianAlong_mulVec (G : ℝ → (X → ℝ) → X → ℝ)
    (x : ℝ → X → ℝ) (t : ℝ) (v : X → ℝ) :
    jacobianAlong G x t *ᵥ v = fderiv ℝ (G t) (x t) v := by
  rw [jacobianAlong, LinearMap.toMatrix'_mulVec]
  rfl

@[tmio T, powerlib_foundation] theorem continuous_jacobianAlong {G : ℝ → (X → ℝ) → X → ℝ}
    (hD : Continuous fun p : ℝ × (X → ℝ) => fderiv ℝ (G p.1) p.2) {x : ℝ → X → ℝ}
    (hx : Continuous x) : Continuous (jacobianAlong G x) := by
  have hc : Continuous fun t => fderiv ℝ (G t) (x t) := hD.comp (continuous_id.prodMk hx)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have : (fun t => jacobianAlong G x t i j) = fun t => fderiv ℝ (G t) (x t) (Pi.single j 1) i := by
    funext t
    simp [jacobianAlong, LinearMap.toMatrix'_apply]
  rw [this]
  exact (continuous_apply i).comp
    ((ContinuousLinearMap.apply ℝ (X → ℝ) (Pi.single j 1)).continuous.comp hc)

/-- The variational matrix `A(t) = Df(x_p(t))` of an autonomous field: `jacobianAlong` of the
constant field. -/
def variationalMatrix (f : (X → ℝ) → X → ℝ) (xp : ℝ → X → ℝ) : ℝ → Matrix X X ℝ :=
  jacobianAlong (fun _ => f) xp

variable {f : (X → ℝ) → X → ℝ} {xp : ℝ → X → ℝ}

@[tmio T, powerlib_foundation] theorem variationalMatrix_apply (t : ℝ) :
    variationalMatrix f xp t = LinearMap.toMatrix' (fderiv ℝ f (xp t)).toLinearMap :=
  rfl

@[tmio T, powerlib_foundation] theorem variationalMatrix_mulVec (t : ℝ) (v : X → ℝ) :
    variationalMatrix f xp t *ᵥ v = fderiv ℝ f (xp t) v :=
  jacobianAlong_mulVec _ _ t v

@[tmio T, powerlib_foundation] theorem variationalMatrix_continuous (hf : ContDiff ℝ 1 f)
    (hxp : Continuous xp) : Continuous (variationalMatrix f xp) :=
  continuous_jacobianAlong ((hf.continuous_fderiv one_ne_zero).comp continuous_snd) hxp

/-- For an autonomous field the variational matrix along `x` is `variationalMatrix f x`. -/
@[tmio T, powerlib_foundation] theorem jacobianAlong_const (f : (X → ℝ) → X → ℝ)
    (x : ℝ → X → ℝ) : jacobianAlong (fun _ => f) x = variationalMatrix f x := rfl

@[tmio T, powerlib_foundation] theorem variationalMatrix_periodic {T : ℝ} (hper : Periodic xp T) :
    Periodic (variationalMatrix f xp) T := by
  intro t
  simp only [variationalMatrix_apply, hper t]

/-- The velocity `f(x_p(t))` solves the variational equation `ẏ = A(t) y`. -/
@[tmio T, powerlib_foundation] theorem velocity_solves_variational (hf : ContDiff ℝ 1 f)
    (hsol : ∀ t, HasDerivAt xp (f (xp t)) t) (s : Set ℝ) :
    IsIntegralCurveOn (fun t => f (xp t)) (vecField (variationalMatrix f xp)) s := by
  intro t _
  have hd : HasFDerivAt f (fderiv ℝ f (xp t)) (xp t) :=
    ((hf.differentiable one_ne_zero) (xp t)).hasFDerivAt
  have h := hd.comp_hasDerivAt t (hsol t)
  rw [vecField, variationalMatrix_mulVec]
  exact h.hasDerivWithinAt

/-- `Φ(T, 0) f(x_p(0)) = f(x_p(0))`: the velocity is a Floquet eigenvector with multiplier `1`. -/
@[tmio T, powerlib_foundation] theorem monodromy_mulVec_velocity (hf : ContDiff ℝ 1 f)
    (hsol : ∀ t, HasDerivAt xp (f (xp t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xp T) :
    monodromy (variationalMatrix f xp) T 0 *ᵥ f (xp 0) = f (xp 0) := by
  have hxp : Continuous xp := continuous_iff_continuousAt.mpr fun t => (hsol t).continuousAt
  have hA := variationalMatrix_continuous hf hxp
  obtain ⟨M, hM⟩ := exists_bound_of_periodic hA (variationalMatrix_periodic hper) hT
  have h := trajectory_eq hA hM (velocity_solves_variational hf hsol (Ici 0)) T hT.le
  rw [monodromy, zero_add, ← h]
  have : xp T = xp 0 := by simpa using hper 0
  rw [this]

/-- A non-equilibrium periodic orbit has the Floquet multiplier `1`. -/
@[tmio T, powerlib_foundation] theorem one_mem_spectrum_monodromy (hf : ContDiff ℝ 1 f)
    (hsol : ∀ t, HasDerivAt xp (f (xp t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xp T)
    (hne : f (xp 0) ≠ 0) :
    (1 : ℂ) ∈ spectrum ℂ ((monodromy (variationalMatrix f xp) T 0).map (algebraMap ℝ ℂ)) := by
  set Mo := monodromy (variationalMatrix f xp) T 0
  have hv := monodromy_mulVec_velocity hf hsol hT hper
  have hdet : (Matrix.scalar X (1 : ℝ) - Mo).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨f (xp 0), hne, ?_⟩
    rw [Matrix.sub_mulVec, show Mo *ᵥ f (xp 0) = f (xp 0) from hv]
    simp
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]
  have hroot : Mo.charpoly.IsRoot 1 := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, hdet]
  simpa using hroot.map (f := algebraMap ℝ ℂ)

end powerlib.Periodic
