import theorem.Periodic.AndronovWittRate
import theorem.Periodic.AndronovWittQuantitative
import theorem.Map.ExactRate

/-! # The Andronov–Witt theorem at the boundary rate `λ = −log ρ/T`

`theorem/Periodic/AndronovWittRate.lean` shows that a nonconstant `T`-periodic orbit `x_*` of
`ẋ = f(x)` attracts nearby solutions, with asymptotic phase, at every rate `λ < −log ρ/T` and at
no rate `λ > −log ρ/T`, `ρ` the spectral radius of the Poincaré Jacobian
`DΠ(p) = sectionMatrix M f(p)`, `p = x_*(0)`. This module decides the boundary rate itself and,
more generally, every rate `λ > 0`: the orbit attracts at the rate `λ`,
`‖x(t) − x_*(t + θ)‖ ≤ C e^{−λt} ‖x(0) − p‖`, **exactly when `DΠ(p)` is power bounded at
`q = e^{−λT}`**, `‖DΠ(p)ᵏ‖ ≤ M qᵏ`, i.e. (`theorem/LTI/PowerBounded.lean`) when every eigenvalue
of `DΠ(p)` has modulus `≤ q` and those of modulus `q` are semisimple. For `λ < −log ρ/T` this
always holds, for `λ > −log ρ/T` never, and at `λ = −log ρ/T` (`q = ρ`) it holds exactly when
the nontrivial multipliers of modulus `ρ` are semisimple: the rate `−log ρ/T` is attained at
semisimple peripheral multipliers and fails at a Jordan block
(`theorem/Periodic/BoundaryRateCycles.lean` gives both on explicit fields).

* **Sufficiency** (`asymptoticPhase_lipschitz_of_norm_pow_le`, `asymptoticPhase_of_norm_pow_le`,
  for `Df` Lipschitz). The solution is read at
  the explicit times `τ(ξ) = T − w ⬝ (ξ − p)`, `w = Mᵀ f(p)/|f(p)|²`
  (`AndronovWittQuantitative.returnTime`): the map `F(ξ) = x(τ(ξ); ξ)` fixes `p`, has the linear
  part `M − f(p) wᵀ = DΠ(p)` and a quadratic remainder (`AndronovWittQuantitative.step_bounds`),
  so it attains the rate `q` of its power-bounded linear part
  (`Map.norm_iterate_sub_le_of_norm_pow_le`): `‖Fᵏ(ξ) − p‖ ≤ 2M qᵏ ‖ξ − p‖`. Its iterates are the
  solution at the accumulated times `t_k` (`AndronovWitt.iterate_poincareMap`), with
  `|τ(Fᵏ ξ) − T| ≤ W ‖Fᵏ ξ − p‖`; the phase `θ = −Σ_j (τ(Fʲ ξ) − T)` has the tail
  `|t_k − kT + θ| ≤ C_θ qᵏ ‖ξ − p‖`, so `t ≤ (k + 1) T + O(‖ξ − p‖)` on `[t_k, t_{k+1}]` and
  `qᵏ ≤ E e^{−λt}` (`asymptoticPhase_of_samples_rate`, the sampling argument of
  `AndronovWittRate.asymptoticPhase_rate_of_section` with the samples given). The phase is a
  Lipschitz function of `ξ`: `F` has the strict derivative `DΠ(p)`, whose eigenvalues have
  modulus `≤ q < (1 + q)/2`, so `F` contracts differences at the rate `(1 + q)/2`
  (`AndronovWittRate.exists_contraction_of_spectrum`) and `τ` is `W`-Lipschitz.
* **Necessity** (`norm_sectionMatrix_pow_le_of_decay`, for `f` of class `C¹`). If the solutions
  from the ball about `p` approach the orbit like `C e^{−λt} ‖x(0) − p‖` (orbital distance only),
  the flow over `kT` has the derivative `Mᵏ` at `p` and the orbit is tangent to `f(p)` near `p`
  (`AndronovWittRate.orbit_tangent`), so the projection `P` along `f(p)` satisfies
  `‖P Mᵏ‖ ≤ ‖P‖ |C| qᵏ`, and `DΠ(p)^{k+1} = P M^{k+1}`: `‖DΠ(p)ᵏ‖ ≤ max(‖P‖ |C|, 1) qᵏ`. This is
  the argument of `AndronovWittRate.spectrum_sectionMatrix_le_of_decay`, which only used it for
  the eigenvalues.
* **The criterion** (`boundaryRate_iff`, `boundaryRate_iff_spectrum`), and in the multipliers
  (`andronov_witt_boundaryRate`): for `λ > 0` the orbit attracts with asymptotic phase at the
  rate `λ` ⇔ it attracts in orbital distance at the rate `λ` ⇔ `1` is a simple multiplier, every
  other multiplier has modulus `≤ e^{−λT}`, and those of modulus `e^{−λT}` are semisimple
  (`ker (M − μ)² = ker (M − μ)`; semisimplicity of `μ ∉ {0, 1}` is the same for `M` and for the
  deflation `DΠ(p)`, `LTI.semisimple_iff_of_sub_mem_span`).
* **`ρ = 0`.** If `DΠ(p)` is nilpotent (every nontrivial multiplier is `0`), the criterion holds
  for every `λ > 0` (all eigenvalues have modulus `0 < e^{−λT}`): the orbit attracts at every
  rate, and no rate is a boundary. The bound "at the rate `ρ = 0`" would be arrival in finite
  time, which fails already for maps (`Map.not_exists_norm_iterate_le_zero`).

Scope.
* As in `theorem/Periodic/AndronovWittRate.lean`: `ẋ = f(x)` on `ℝ^{Fin n}` with the sup norm,
  solutions on `[0, ∞)` (Mathlib `IsIntegralCurveOn`), `x_*` a global `T`-periodic solution
  (`T > 0`, not necessarily minimal), `f(x_*(0)) ≠ 0` for the necessity. Sufficiency needs `f`
  differentiable and globally `K`-Lipschitz with `Df` globally `L₂`-Lipschitz (the setting of
  `theorem/Periodic/AndronovWittQuantitative.lean`, which gives the quadratic remainder of `F`);
  necessity needs `f` of class `C¹` and globally Lipschitz. For a field that is only `C¹` the
  remainder of `F` is only `o(‖ξ − p‖)`, and sufficiency at the boundary is false in general, as
  for maps (`theorem/Map/ExactRateCounterexample.lean`): `BoundaryRateC1.c1FieldLip_boundaryRate`
  is a `C¹`, globally Lipschitz field with simple multipliers that attracts at every rate below `a`
  but not at `a` (for `λ < −log ρ/T` it is `AndronovWittRate.andronov_witt_rate`). Fields without a
  global Lipschitz bound are treated in `theorem/Periodic/AndronovWittBoundaryRateLocal.lean`
  (`AndronovWittBoundaryRateLocal.andronov_witt_boundaryRate_local`, `f` of class `C²`).
* The rate is measured from `x_*(0)`: solutions with `‖x(0) − x_*(0)‖ < δ`; the phase is a
  Lipschitz function `Θ(x(0))`, `Θ(x_*(0)) = 0` (in the criterion: a phase `θ` of each solution
  with `|θ| ≤ C ‖x(0) − x_*(0)‖`). The uniform version from every point `x_*(σ)` of the orbit and
  the orbital-distance form from the whole orbit are
  `AndronovWittBoundaryRateLocal.asymptoticPhase_boundaryRate`,
  `AndronovWittBoundaryRateLocal.infDist_orbit_boundaryRate` (criterion
  `AndronovWittBoundaryRateLocal.boundaryRate_iff_uniform`); the constants of sufficiency (radius
  `min(r/(2M + 1), q(1 − q)/(4c₂M² + 1))`, `r = T/(2(W + 1))`, `c₂` =
  `AndronovWittQuantitative.curvature`) are stated in
  `AndronovWittBoundaryRateLocal.asymptoticPhase_boundaryRate_explicit`.
* Generic mathematics; no model family.

Source: A. A. Andronov and A. A. Witt, "Zur Stabilität nach Liapounoff", Phys. Z. Sowjetunion 4
(1933); Coddington and Levinson, *Theory of Ordinary Differential Equations*, Ch. 13 §2 (orbital
asymptotic stability with asymptotic phase); Hartman, *Ordinary Differential Equations* (the
asymptotic phase); Horn and Johnson, *Matrix Analysis*, §5.6 (power-bounded matrices); the open
item of `theorem/Periodic/AndronovWittRate.lean` (Scope: "The rate `−log ρ/T` itself is not
decided here (one expects it to be attained when the eigenvalues of modulus `ρ` are semisimple
and to fail at a Jordan block; neither is proved)").

Results.
* `asymptoticPhase_of_samples_rate` — the asymptotic phase at the exact rate `λ = −log q/T` from
  samples `‖Πᵏ(x(0)) − p‖ ≤ C₁ qᵏ d` of a solution at accumulated return times.
* `asymptoticPhase_lipschitz_of_norm_pow_le`, `asymptoticPhase_of_norm_pow_le` — sufficiency:
  `‖DΠ(p)ᵏ‖ ≤ M e^{−λkT}` gives the asymptotic phase at the rate `λ`, a Lipschitz function of
  the initial state.
* `norm_sectionMatrix_pow_le_of_decay` — necessity: orbital decay at the rate `λ` gives
  `‖DΠ(p)ᵏ‖ ≤ max(‖P‖ |C|, 1) e^{−λkT}`.
* **The theorem**: `boundaryRate_iff` (phase form ⇔ power bound, orbital form ⇔ power bound),
  `boundaryRate_iff_spectrum` (the eigenvalues of `DΠ(p)`), `andronov_witt_boundaryRate` (the
  multipliers).

Corrections.
None: the boundary case that `theorem/Periodic/AndronovWittRate.lean` left open. Its expectation
is confirmed: at `λ = −log ρ/T` the rate is attained exactly when the multipliers of modulus `ρ`
are semisimple.

Family and connection conclusions.
None: static evidence on autonomous ODEs (orbital stability of a periodic orbit at a given rate).
-/

noncomputable section
namespace powerlib.Periodic.AndronovWittBoundaryRate

open Set Matrix Function Filter Topology
open scoped Matrix.Norms.Operator
open FlowDerivative FlipOrbit PoincareSection

variable {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ} {K L₂ : NNReal}

/-- The orbit of a `T`-periodic solution of a `C¹` field is a Lipschitz function of time. -/
@[tmio T, powerlib_foundation] private theorem exists_bound_orbit (hf : ContDiff ℝ 1 f)
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) : ∃ B : ℝ, 0 ≤ B ∧ ∀ a b, ‖xs a - xs b‖ ≤ B * |a - b| := by
  have hxc : Continuous xs := continuous_iff_continuousAt.2 fun t => (hxs t).continuousAt
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hf.continuous.comp hxc).continuousOn
  have hL : LipschitzWith (Real.toNNReal B) xs :=
    lipschitzWith_of_nnnorm_deriv_le (fun t => (hxs t).differentiableAt) fun t => by
      obtain ⟨y, hy, hty⟩ := hper.exists_mem_Ico₀ hT t
      rw [(hxs t).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal', hty]
      exact (hB y (Ico_subset_Icc_self hy)).trans (le_max_left _ _)
  refine ⟨Real.toNNReal B, (Real.toNNReal B).2, fun a b => ?_⟩
  have h := hL.dist_le_mul a b
  rwa [dist_eq_norm, Real.dist_eq] at h

/-! ## The asymptotic phase at the exact rate from samples -/

/-- **The asymptotic phase at the exact rate from samples.** Let `x_*` be `T`-periodic and
`B`-Lipschitz, `x` a solution on `[0, ∞)`, `τ` any return time with Poincaré map
`Π = poincareMap τ`, and `q = e^{−λT}`, `λ > 0`. If the samples decay at the rate `q`,
`‖Πᵏ(x(0)) − p‖ ≤ C₁ qᵏ d`, and the return times satisfy `|τ(Πᵏ(x(0))) − T| ≤ L ‖Πᵏ(x(0)) − p‖`
with `L C₁ d ≤ T/2`, then the phase `θ = −Σ_j (τ(Πʲ(x(0))) − T)` has `|θ| ≤ C_θ d`,
`C_θ = L C₁/(1 − q)`, and for `d ≤ D₀` and all `t ≥ 0`
`‖x(t) − x_*(t + θ)‖ ≤ e^{3KT/2} (C₁ + B C_θ) e^{λ(T + 2 C_θ D₀)} e^{−λt} d`: the rate `λ` itself,
since the crossing times satisfy `t_k = kT − θ + O(qᵏ)`. -/
@[tmio T, powerlib_foundation] theorem asymptoticPhase_of_samples_rate
    (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Periodic xs T) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ a b, ‖xs a - xs b‖ ≤ B * |a - b|) (τ : (Fin n → ℝ) → ℝ) {x : ℝ → Fin n → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => f) (Ici 0)) {lam C₁ L d D₀ : ℝ} (hlam : 0 < lam)
    (hC₁ : 0 ≤ C₁) (hL : 0 ≤ L) (hd : 0 ≤ d) (hdD : d ≤ D₀) (hsmall : L * C₁ * d ≤ T / 2)
    (hy : ∀ k : ℕ, ‖(poincareMap hfK τ)^[k] (x 0) - xs 0‖ ≤
      C₁ * Real.exp (-(lam * T)) ^ k * d)
    (hτL : ∀ k : ℕ, |τ ((poincareMap hfK τ)^[k] (x 0)) - T| ≤
      L * ‖(poincareMap hfK τ)^[k] (x 0) - xs 0‖) :
    |∑' j : ℕ, (τ ((poincareMap hfK τ)^[j] (x 0)) - T)| ≤
        L * C₁ / (1 - Real.exp (-(lam * T))) * d ∧
      ∀ t, 0 ≤ t → ‖x t - xs (t - ∑' j : ℕ, (τ ((poincareMap hfK τ)^[j] (x 0)) - T))‖ ≤
        Real.exp (K * (3 * T / 2)) * (C₁ + B * (L * C₁ / (1 - Real.exp (-(lam * T))))) *
          Real.exp (lam * (T + 2 * (L * C₁ / (1 - Real.exp (-(lam * T)))) * D₀)) *
          Real.exp (-(lam * t)) * d := by
  set P := poincareMap hfK τ with hP
  set p := xs 0 with hp
  set q := Real.exp (-(lam * T)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h1q : 0 < 1 - q := by linarith
  set Cθ := L * C₁ / (1 - q) with hCθ
  have hCθ0 : 0 ≤ Cθ := by positivity
  set ξ := x 0 with hξ
  have hu : ∀ j : ℕ, |τ (P^[j] ξ) - T| ≤ L * C₁ * d * q ^ j := fun j => by
    refine (hτL j).trans ?_
    calc L * ‖P^[j] ξ - p‖ ≤ L * (C₁ * q ^ j * d) := mul_le_mul_of_nonneg_left (hy j) hL
      _ = L * C₁ * d * q ^ j := by ring
  have hτs : ∀ k : ℕ, |τ (P^[k] ξ) - T| ≤ T / 2 := fun k => by
    refine (hu k).trans ?_
    have h1 : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have h2 : 0 ≤ L * C₁ * d := by positivity
    nlinarith
  have hτpos : ∀ k : ℕ, T / 2 ≤ τ (P^[k] ξ) := fun k => by
    have := abs_le.1 (hτs k); linarith
  have hτup : ∀ k : ℕ, τ (P^[k] ξ) ≤ 3 * T / 2 := fun k => by
    have := abs_le.1 (hτs k); linarith
  -- the accumulated return times
  set tt : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, τ (P^[j] ξ) with htt
  have htt_iter : ∀ k : ℕ, P^[k] ξ = x (tt k) := fun k =>
    AndronovWitt.iterate_poincareMap hfK τ hx k fun j _ => le_trans (by linarith) (hτpos j)
  have htt_succ : ∀ k : ℕ, tt (k + 1) = tt k + τ (P^[k] ξ) := fun k =>
    Finset.sum_range_succ _ _
  have htt_ge : ∀ k : ℕ, (k : ℝ) * (T / 2) ≤ tt k := fun k => by
    induction k with
    | zero => simp [htt]
    | succ k ih => rw [htt_succ]; push_cast; linarith [hτpos k]
  set u : ℕ → ℝ := fun j => τ (P^[j] ξ) - T with hu'
  have husum : Summable u :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0.le hq1).mul_left (L * C₁ * d))
      fun j => by rw [Real.norm_eq_abs]; exact hu j
  set θ' := ∑' j, u j with hθ'
  have htail : ∀ k : ℕ, |tt k - k * T - θ'| ≤ Cθ * d * q ^ k := fun k => by
    have hsplit := husum.sum_add_tsum_nat_add k
    have hsum' : tt k - k * T = ∑ j ∈ Finset.range k, u j := by
      simp only [htt, hu', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    have he : tt k - k * T - θ' = -∑' j, u (j + k) := by
      rw [hsum', hθ', ← hsplit]; ring
    rw [he, abs_neg]
    have hg : HasSum (fun j : ℕ => L * C₁ * d * q ^ k * q ^ j)
        (L * C₁ * d * q ^ k * (1 - q)⁻¹) :=
      (hasSum_geometric_of_lt_one hq0.le hq1).mul_left _
    have hb := tsum_of_norm_bounded hg fun j => by
      rw [Real.norm_eq_abs]
      calc |u (j + k)| ≤ L * C₁ * d * q ^ (j + k) := hu (j + k)
        _ = L * C₁ * d * q ^ k * q ^ j := by rw [pow_add]; ring
    rw [Real.norm_eq_abs] at hb
    calc |∑' j, u (j + k)| ≤ L * C₁ * d * q ^ k * (1 - q)⁻¹ := hb
      _ = Cθ * d * q ^ k := by rw [hCθ]; field_simp
  have hθ'b : |θ'| ≤ Cθ * d := by
    have h := htail 0
    simpa [htt] using h
  refine ⟨hθ'b, fun t ht => ?_⟩
  -- the period containing `t`
  have hex : ∃ k : ℕ, t < tt (k + 1) := by
    obtain ⟨k, hk⟩ := exists_nat_gt (t / (T / 2))
    refine ⟨k, lt_of_lt_of_le ?_ (htt_ge (k + 1))⟩
    rw [div_lt_iff₀ (by positivity)] at hk
    push_cast; nlinarith
  classical
  set k := Nat.find hex with hk
  have hk1 : t < tt (k + 1) := Nat.find_spec hex
  have hk0 : tt k ≤ t := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]; simpa [htt] using ht
    · have := Nat.find_min hex (show k - 1 < k by omega)
      rw [Nat.sub_add_cancel hpos] at this
      exact not_lt.1 this
  set Θ := -θ' with hΘ
  -- Grönwall on `[t_k, t]`
  have hxs' : IsIntegralCurveOn (fun r => xs (r + Θ)) (fun _ => f) (Icc (tt k) t) :=
    fun r _ => ((hxs (r + Θ)).comp_add_const r Θ).hasDerivWithinAt
  have htk0 : 0 ≤ tt k := le_trans (by positivity) (htt_ge k)
  have hxI : IsIntegralCurveOn x (fun _ => f) (Icc (tt k) t) :=
    hx.mono fun r hr => mem_Ici.2 (htk0.trans hr.1)
  have hgr := dist_le_of_isIntegralCurveOn_Icc (fun _ => hfK) hxI hxs' t ⟨hk0, le_rfl⟩
  rw [dist_eq_norm, dist_eq_norm] at hgr
  -- the deviation at the crossing `t_k`
  have hdev : ‖x (tt k) - xs (tt k + Θ)‖ ≤ (C₁ + B * Cθ) * q ^ k * d := by
    have hpk : xs (k * T) = p := hper.nat_mul_eq k
    calc ‖x (tt k) - xs (tt k + Θ)‖ = ‖(P^[k] ξ - p) + (xs (k * T) - xs (tt k + Θ))‖ := by
          rw [htt_iter, hpk]; abel_nf
      _ ≤ ‖P^[k] ξ - p‖ + ‖xs (k * T) - xs (tt k + Θ)‖ := norm_add_le _ _
      _ ≤ C₁ * q ^ k * d + B * |k * T - (tt k + Θ)| := add_le_add (hy k) (hB _ _)
      _ = C₁ * q ^ k * d + B * |tt k - k * T - θ'| := by
          rw [hΘ, abs_sub_comm]; ring_nf
      _ ≤ C₁ * q ^ k * d + B * (Cθ * d * q ^ k) := by gcongr; exact htail k
      _ = (C₁ + B * Cθ) * q ^ k * d := by ring
  -- the rate
  set E₀ := Real.exp (lam * (T + 2 * Cθ * D₀)) with hE₀
  have hqk : q ^ k ≤ E₀ * Real.exp (-(lam * t)) := by
    have h1 : tt (k + 1) ≤ (k + 1 : ℕ) * T + 2 * Cθ * D₀ := by
      have h2 := htail (k + 1)
      have h3 : Cθ * d * q ^ (k + 1) ≤ Cθ * d := by
        have := pow_le_one₀ hq0.le hq1.le (n := k + 1)
        have : 0 ≤ Cθ * d := mul_nonneg hCθ0 hd
        nlinarith
      have h4 : Cθ * d ≤ Cθ * D₀ := mul_le_mul_of_nonneg_left hdD hCθ0
      have := abs_le.1 h2
      have := abs_le.1 hθ'b
      linarith
    have h5 : q ^ k = Real.exp (-(lam * (k * T))) := by
      rw [hq, ← Real.exp_nat_mul]; ring_nf
    rw [h5, hE₀, ← Real.exp_add, Real.exp_le_exp]
    push_cast at h1
    nlinarith
  have hgap : t - tt k ≤ 3 * T / 2 := by
    have := htt_succ k; linarith [hτup k]
  have e1 : t - θ' = t + Θ := by rw [hΘ]; ring
  rw [e1]
  calc ‖x t - xs (t + Θ)‖ ≤ ‖x (tt k) - xs (tt k + Θ)‖ * Real.exp (K * (t - tt k)) := hgr
    _ ≤ (C₁ + B * Cθ) * q ^ k * d * Real.exp (K * (3 * T / 2)) := by
        have he : Real.exp (K * (t - tt k)) ≤ Real.exp (K * (3 * T / 2)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hgap K.2)
        exact mul_le_mul hdev he (Real.exp_pos _).le (by positivity)
    _ ≤ (C₁ + B * Cθ) * (E₀ * Real.exp (-(lam * t))) * d * Real.exp (K * (3 * T / 2)) := by
        have hNB : 0 ≤ C₁ + B * Cθ := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hqk hNB) hd) (Real.exp_pos _).le
    _ = Real.exp (K * (3 * T / 2)) * (C₁ + B * Cθ) * E₀ * Real.exp (-(lam * t)) * d := by ring

/-! ## Sufficiency -/

/-- `|w ⬝ y| ≤ (Σᵢ |wᵢ|) ‖y‖` in the sup norm. -/
@[tmio T, powerlib_foundation] private theorem abs_dotProduct_le_sum (w y : Fin n → ℝ) :
    |w ⬝ᵥ y| ≤ (∑ i, |w i|) * ‖y‖ := by
  rw [dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i)
    (abs_nonneg _)

/-- The solution read at the explicit time `T − w ⬝ (ξ − p)` has the strict derivative
`M − f(p) wᵀ` at `p = x_*(0)`. -/
@[tmio T, powerlib_foundation] private theorem hasStrictFDerivAt_timeShift (hf : ContDiff ℝ 1 f)
    (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Periodic xs T) (w : Fin n → ℝ) :
    HasStrictFDerivAt (poincareMap hfK (AndronovWittQuantitative.returnTime T w (xs 0)))
      (Matrix.toLin' (monodromy (variationalMatrix f xs) T 0 -
        vecMulVec (f (xs 0)) w)).toContinuousLinearMap (xs 0) := by
  set p := xs 0 with hp
  set τ := AndronovWittQuantitative.returnTime T w p with hτ
  have hfix : xs T = p := by simpa using hper 0
  have hFlD := hasStrictFDerivAt_flow_prod hf hfK hxs hT
  rw [show f (xs T) = f p by rw [hfix]] at hFlD
  have hτD : HasStrictFDerivAt τ (-dotCLM w) p := by
    have e : τ = fun ξ => (T + dotCLM w p) - dotCLM w ξ := by
      funext ξ
      simp only [hτ, AndronovWittQuantitative.returnTime, dotCLM_apply, dotProduct_sub]
      ring
    rw [e]
    exact (hasStrictFDerivAt_const _ p).sub (dotCLM w).hasStrictFDerivAt |>.congr_fderiv
      (by simp)
  have hτp : τ p = T := by simp [hτ, AndronovWittQuantitative.returnTime]
  have hpair : HasStrictFDerivAt (fun ξ : Fin n → ℝ => (ξ, τ ξ))
      ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (-dotCLM w)) p :=
    (hasStrictFDerivAt_id p).prodMk hτD
  have hcomp := HasStrictFDerivAt.comp p (hτp ▸ hFlD : HasStrictFDerivAt
    (fun q : (Fin n → ℝ) × ℝ =>
      flow (G := fun _ => f) (hfK.continuous.comp continuous_snd) (fun _ => hfK) 0 q.1 q.2) _
        (p, τ p)) hpair
  refine hcomp.congr_fderiv ?_
  ext1 e
  have hMT : transition (variationalMatrix f xs) (τ p) 0 =
      monodromy (variationalMatrix f xs) T 0 := by
    rw [hτp, monodromy, zero_add]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, _root_.add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd',
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, _root_.neg_apply,
    dotCLM_apply, hMT]
  have hv : vecMulVec (f p) w *ᵥ e = (w ⬝ᵥ e) • f p := by
    funext i
    simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [Matrix.sub_mulVec, hv, sub_eq_add_neg, neg_smul]

/-- **Sufficiency, with a Lipschitz asymptotic phase: a power-bounded Poincaré Jacobian gives
the rate `λ`.** Let `x_*` be a `T`-periodic solution of `ẋ = f(x)`, `f` differentiable and
globally `K`-Lipschitz with `L₂`-Lipschitz derivative, and let the Poincaré Jacobian
`DΠ(p) = sectionMatrix M f(p)`, `p = x_*(0)`, satisfy `‖DΠ(p)ᵏ‖ ≤ M₀ e^{−λkT}` for all `k`,
`λ > 0`. Then there are `δ > 0`, `C, L ≥ 0` and a phase function `Θ` with `Θ(p) = 0`,
`L`-Lipschitz on the ball `‖ξ − p‖ < δ`, such that every solution `x` on `[0, ∞)` with
`‖x(0) − p‖ < δ` satisfies `‖x(t) − x_*(t + Θ(x(0)))‖ ≤ C e^{−λt} ‖x(0) − p‖` for `t ≥ 0`. The
phase is `Θ(ξ) = −Σ_j (τ(Fʲ ξ) − T)` for the time-shift map `F` of
`AndronovWittQuantitative.returnTime`. -/
@[tmio T, powerlib_foundation] theorem asymptoticPhase_lipschitz_of_norm_pow_le
    (hfd : Differentiable ℝ f) (hfK : LipschitzWith K f) (hL : LipschitzWith L₂ (fderiv ℝ f))
    {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T)
    (hper : Periodic xs T) {lam M₀ : ℝ} (hlam : 0 < lam)
    (hpow : ∀ k : ℕ, ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
      M₀ * Real.exp (-(lam * T)) ^ k) :
    ∃ δ C L : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ L ∧ ∃ Θ : (Fin n → ℝ) → ℝ, Θ (xs 0) = 0 ∧
      (∀ ξ ξ', ‖ξ - xs 0‖ < δ → ‖ξ' - xs 0‖ < δ → |Θ ξ - Θ ξ'| ≤ L * ‖ξ - ξ'‖) ∧
      ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs 0‖ < δ →
        ∀ t, 0 ≤ t → ‖x t - xs (t + Θ (x 0))‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖ := by
  have hf : ContDiff ℝ 1 f := contDiff_one_iff_fderiv.2 ⟨hfd, hL.continuous⟩
  set p := xs 0 with hp
  set v := f p with hv
  set M := monodromy (variationalMatrix f xs) T 0 with hM
  set w : Fin n → ℝ := (v ⬝ᵥ v)⁻¹ • (v ᵥ* M) with hw
  set W := ∑ i, |w i| with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => abs_nonneg _
  set S := sectionMatrix M v with hS
  have hSD : M - vecMulVec v w = S := rfl
  set τ := AndronovWittQuantitative.returnTime T w p with hτ
  set F := poincareMap hfK τ with hF
  set q := Real.exp (-(lam * T)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h1q : 0 < 1 - q := by linarith
  set c₂ := AndronovWittQuantitative.curvature K L₂ T ‖v‖ W with hc₂
  have hc₂0 : 0 ≤ c₂ := by
    rw [hc₂, AndronovWittQuantitative.curvature, AndronovWittQuantitative.growth,
      AndronovWittQuantitative.speed]
    have := K.2; have := L₂.2
    positivity
  set M' := max M₀ 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hpow' : ∀ k : ℕ, ‖S ^ k‖ ≤ M' * q ^ k := fun k =>
    (hpow k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq0.le k))
  -- the radius where the step bounds hold
  set r := T / (2 * (W + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hWr : W * r ≤ T / 2 := by
    rw [hr, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hstep : ∀ ξ, ‖ξ - p‖ ≤ r → |τ ξ - T| ≤ W * ‖ξ - p‖ ∧
      ‖F ξ - p - S *ᵥ (ξ - p)‖ ≤ c₂ * ‖ξ - p‖ ^ 2 := fun ξ hξ => by
    have h := AndronovWittQuantitative.step_bounds hfd hfK hL hxs hT hper w (W := W) le_rfl
      (ξ := ξ) ((mul_le_mul_of_nonneg_left hξ hW0).trans hWr)
    exact ⟨h.1, by rw [← hSD]; exact h.2.2⟩
  have hFp : F p = p := (Map.hasFDerivAt_of_norm_sub_le_sq hr0 fun ξ hξ => (hstep ξ hξ).2).1
  -- the radius of the rate
  set δ₁ := min (r / (2 * M' + 1)) (q * (1 - q) / (4 * c₂ * M' ^ 2 + 1)) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min (by positivity) (by positivity)
  have hδr : 2 * M' * δ₁ ≤ r := by
    have h1 : δ₁ ≤ r / (2 * M' + 1) := min_le_left _ _
    have h2 : (2 * M' + 1) * δ₁ ≤ r := by rwa [le_div_iff₀' (by positivity)] at h1
    nlinarith
  have hδc : 4 * c₂ * M' ^ 2 * δ₁ ≤ q * (1 - q) := by
    have h1 : δ₁ ≤ q * (1 - q) / (4 * c₂ * M' ^ 2 + 1) := min_le_right _ _
    have h2 : (4 * c₂ * M' ^ 2 + 1) * δ₁ ≤ q * (1 - q) := by
      rwa [le_div_iff₀' (by positivity)] at h1
    nlinarith
  have hdecay : ∀ ξ, ‖ξ - p‖ ≤ δ₁ → ∀ k : ℕ, ‖F^[k] ξ - p‖ ≤ 2 * M' * q ^ k * ‖ξ - p‖ :=
    fun ξ hξ k => Map.norm_iterate_sub_le_of_norm_pow_le hc₂0 (fun ξ hξ => (hstep ξ hξ).2) hq0
      hq1 hM'0 hpow' hδr hδc hξ k
  have hτL : ∀ ξ, ‖ξ - p‖ ≤ δ₁ → ∀ k : ℕ, |τ (F^[k] ξ) - T| ≤ W * ‖F^[k] ξ - p‖ :=
    fun ξ hξ k => by
      refine (hstep _ ?_).1
      refine (hdecay ξ hξ k).trans (le_trans ?_ hδr)
      have h1 : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have h2 : 2 * M' * q ^ k ≤ 2 * M' := by nlinarith
      calc 2 * M' * q ^ k * ‖ξ - p‖ ≤ 2 * M' * ‖ξ - p‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ ≤ 2 * M' * δ₁ := mul_le_mul_of_nonneg_left hξ (by positivity)
  -- the contraction of differences, at the rate `(1 + q)/2`
  have hspec : ∀ μ ∈ spectrum ℂ (S.map (algebraMap ℝ ℂ)), ‖μ‖ < (1 + q) / 2 := fun μ hμ =>
    (((LTI.exists_norm_pow_le_iff_real S hq0).1 ⟨M', hpow'⟩).1 μ hμ).trans_lt (by linarith)
  have hFD : HasStrictFDerivAt F (Matrix.toLin' S).toContinuousLinearMap p := by
    rw [← hSD]; exact hasStrictFDerivAt_timeShift hf hfK hxs hT hper w
  obtain ⟨r₁, N, hr₁, hN, hcon⟩ := AndronovWittRate.exists_contraction_of_spectrum hFD hFp
    (by positivity) (by linarith) hspec
  set q' := (1 + q) / 2 with hq'
  have hq'0 : 0 < q' := by positivity
  have hq'1 : q' < 1 := by linarith
  -- the phase
  set Θ : (Fin n → ℝ) → ℝ := fun ξ => -∑' j : ℕ, (τ (F^[j] ξ) - T) with hΘ
  set δ := min δ₁ r₁ with hδ
  have hδ0 : 0 < δ := lt_min hδ₁0 hr₁
  have hsum : ∀ ξ, ‖ξ - p‖ < δ → Summable fun j : ℕ => τ (F^[j] ξ) - T := fun ξ hξ =>
    Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left (W * (2 * M' * ‖ξ - p‖)))
      fun j => by
        rw [Real.norm_eq_abs]
        refine (hτL ξ (hξ.le.trans (min_le_left _ _)) j).trans ?_
        calc W * ‖F^[j] ξ - p‖ ≤ W * (2 * M' * q ^ j * ‖ξ - p‖) :=
              mul_le_mul_of_nonneg_left (hdecay ξ (hξ.le.trans (min_le_left _ _)) j) hW0
          _ = W * (2 * M' * ‖ξ - p‖) * q ^ j := by ring
  have hΘp : Θ p = 0 := by
    simp [hΘ, Function.iterate_fixed hFp, hτ, AndronovWittQuantitative.returnTime]
  set Lθ := W * N / (1 - q') with hLθ
  have hLθ0 : 0 ≤ Lθ := by
    have : 0 < 1 - q' := by linarith
    positivity
  have hΘL : ∀ ξ ξ', ‖ξ - p‖ < δ → ‖ξ' - p‖ < δ → |Θ ξ - Θ ξ'| ≤ Lθ * ‖ξ - ξ'‖ :=
    fun ξ ξ' hξ hξ' => by
      have e : Θ ξ - Θ ξ' = ∑' j : ℕ, (τ (F^[j] ξ') - τ (F^[j] ξ)) := by
        rw [show (fun j : ℕ => τ (F^[j] ξ') - τ (F^[j] ξ)) =
          fun j => (τ (F^[j] ξ') - T) - (τ (F^[j] ξ) - T) from funext fun j => by ring]
        rw [(hsum ξ' hξ').tsum_sub (hsum ξ hξ)]; simp only [hΘ]; ring
      rw [e]
      have hg : HasSum (fun j : ℕ => W * N * ‖ξ - ξ'‖ * q' ^ j)
          (W * N * ‖ξ - ξ'‖ * (1 - q')⁻¹) :=
        (hasSum_geometric_of_lt_one hq'0.le hq'1).mul_left _
      have h := tsum_of_norm_bounded (f := fun j : ℕ => τ (F^[j] ξ') - τ (F^[j] ξ)) hg
        fun j => by
          rw [Real.norm_eq_abs]
          have hτd : τ (F^[j] ξ') - τ (F^[j] ξ) = w ⬝ᵥ (F^[j] ξ - F^[j] ξ') := by
            simp only [hτ, AndronovWittQuantitative.returnTime, dotProduct_sub]; ring
          rw [hτd]
          refine (abs_dotProduct_le_sum w _).trans ?_
          have hc := hcon ξ ξ' (hξ.trans_le (min_le_right _ _))
            (hξ'.trans_le (min_le_right _ _)) j
          calc W * ‖F^[j] ξ - F^[j] ξ'‖ ≤ W * (N * q' ^ j * ‖ξ - ξ'‖) :=
                mul_le_mul_of_nonneg_left hc hW0
            _ = W * N * ‖ξ - ξ'‖ * q' ^ j := by ring
      rw [Real.norm_eq_abs] at h
      calc _ ≤ _ := h
        _ = Lθ * ‖ξ - ξ'‖ := by rw [hLθ]; field_simp
  -- the rate
  obtain ⟨B, hB0, hB⟩ := exists_bound_orbit hf hxs hT hper
  set Cθ := W * (2 * M') / (1 - q) with hCθ
  set Cs := Real.exp (K * (3 * T / 2)) * (2 * M' + B * Cθ) *
    Real.exp (lam * (T + 2 * Cθ * δ₁)) with hCs
  have hCθ0 : 0 ≤ Cθ := by positivity
  have hCs0 : 0 ≤ Cs := by positivity
  refine ⟨δ, Cs, Lθ, hδ0, hCs0, hLθ0, Θ, hΘp, hΘL, fun x hx hx0 t ht => ?_⟩
  set d := ‖x 0 - p‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hdδ : d ≤ δ₁ := hx0.le.trans (min_le_left _ _)
  have hsmall : W * (2 * M') * d ≤ T / 2 := by
    calc W * (2 * M') * d ≤ W * (2 * M' * δ₁) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdδ (by positivity)) hW0
      _ ≤ W * r := mul_le_mul_of_nonneg_left hδr hW0
      _ ≤ T / 2 := hWr
  obtain ⟨-, hrate⟩ := asymptoticPhase_of_samples_rate hfK hxs hT hper hB0 hB τ hx hlam
    (by positivity : (0 : ℝ) ≤ 2 * M') hW0 hd0 hdδ hsmall
    (fun k => by have := hdecay (x 0) hdδ k; rwa [mul_assoc (2 * M')] at this ⊢)
    (hτL (x 0) hdδ)
  have e : t + Θ (x 0) = t - ∑' j : ℕ, (τ (F^[j] (x 0)) - T) := by
    simp only [hΘ]; ring
  rw [e]
  refine (hrate t ht).trans_eq ?_
  rw [hCs, hCθ]

/-- **Sufficiency: a power-bounded Poincaré Jacobian gives the asymptotic phase at the rate
`λ`.** Under the hypotheses of `asymptoticPhase_lipschitz_of_norm_pow_le` there are `δ > 0`,
`C ≥ 0` such that every solution `x` on `[0, ∞)` with `‖x(0) − p‖ < δ` has a phase `θ`,
`|θ| ≤ C ‖x(0) − p‖`, with `‖x(t) − x_*(t + θ)‖ ≤ C e^{−λt} ‖x(0) − p‖` for all `t ≥ 0`. -/
@[tmio T, powerlib_foundation] theorem asymptoticPhase_of_norm_pow_le (hfd : Differentiable ℝ f)
    (hfK : LipschitzWith K f) (hL : LipschitzWith L₂ (fderiv ℝ f)) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    {lam M₀ : ℝ} (hlam : 0 < lam)
    (hpow : ∀ k : ℕ, ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
      M₀ * Real.exp (-(lam * T)) ^ k) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      ‖x 0 - xs 0‖ < δ → ∃ θ : ℝ, |θ| ≤ C * ‖x 0 - xs 0‖ ∧
        ∀ t, 0 ≤ t → ‖x t - xs (t + θ)‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖ := by
  obtain ⟨δ, C, L, hδ, hC, hL0, Θ, hΘp, hΘL, hrate⟩ :=
    asymptoticPhase_lipschitz_of_norm_pow_le hfd hfK hL hxs hT hper hlam hpow
  refine ⟨δ, max C L, hδ, le_max_of_le_left hC, fun x hx hx0 => ⟨Θ (x 0), ?_, fun t ht => ?_⟩⟩
  · have h := hΘL (x 0) (xs 0) hx0 (by simpa using hδ)
    rw [hΘp, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · refine (hrate x hx hx0 t ht).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le) (norm_nonneg _)

/-! ## Necessity -/

/-- **A map attracted to a set tangent to `ker P` has `P A` small** (the argument of
`AndronovWittRate.spectrum_sectionMatrix_le_of_decay`). Let `Φ` have the derivative `A` at a
fixed point `p`, map the ball `‖ξ − p‖ < δ` into the `c ‖ξ − p‖`-neighbourhood of a set `O`
tangent to `ker P` at `p`. Then `‖P A h‖ ≤ ‖P‖ |c| ‖h‖`. -/
@[tmio T, powerlib_foundation] private theorem norm_proj_mulVec_le
    {Φ : (Fin n → ℝ) → Fin n → ℝ} {p : Fin n → ℝ} {A P : Matrix (Fin n) (Fin n) ℝ}
    {O : Set (Fin n → ℝ)} (hO : O.Nonempty)
    (hΦ : HasFDerivAt Φ (Matrix.toLin' A).toContinuousLinearMap p) (hΦp : Φ p = p)
    {δ c : ℝ} (hδ : 0 < δ) (hdec : ∀ ξ, ‖ξ - p‖ < δ → Metric.infDist (Φ ξ) O ≤ c * ‖ξ - p‖)
    (htan : ∀ η > 0, ∃ ρ > 0, ∀ z ∈ O, ‖z - p‖ < ρ → ‖P *ᵥ (z - p)‖ ≤ η * ‖z - p‖)
    (h : Fin n → ℝ) : ‖P *ᵥ (A *ᵥ h)‖ ≤ ‖P‖ * |c| * ‖h‖ := by
  set R := |c| + 2 + ‖A‖ with hR
  have hR0 : 0 ≤ R := by positivity
  set Q := ‖h‖ * (2 * ‖P‖ + R) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have key : ∀ η, 0 < η → η ≤ 1 → ‖P *ᵥ (A *ᵥ h)‖ ≤ ‖P‖ * |c| * ‖h‖ + η * Q := by
    intro η hη hη1
    rcases eq_or_ne h 0 with rfl | hh
    · simp [hQ]
    have hh0 : 0 < ‖h‖ := norm_pos_iff.2 hh
    obtain ⟨ρ₂, hρ₂, hG⟩ := htan η hη
    obtain ⟨ρ₁, hρ₁, hb⟩ := Metric.eventually_nhds_iff.1 (hΦ.isLittleO.def hη)
    set m₀ := min (min δ ρ₁) (ρ₂ / (R + 1)) with hm₀
    have hm₀0 : 0 < m₀ := lt_min (lt_min hδ hρ₁) (by positivity)
    have hm₁ : m₀ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have hm₂ : m₀ ≤ ρ₁ := (min_le_left _ _).trans (min_le_right _ _)
    have hm₃ : m₀ ≤ ρ₂ / (R + 1) := min_le_right _ _
    set ε := m₀ / (2 * ‖h‖) with hε
    have hε0 : 0 < ε := by positivity
    set d := ε * ‖h‖ with hd
    have hdm : d = m₀ / 2 := by rw [hd, hε]; field_simp
    have hd0 : 0 < d := by positivity
    set e := ε • h with he
    have hen : ‖e‖ = d := by rw [he, norm_smul, Real.norm_of_nonneg hε0.le]
    have hpe : ‖(p + e) - p‖ = d := by rw [add_sub_cancel_left, hen]
    have hdist := hdec (p + e) (by rw [hpe, hdm]; linarith)
    rw [hpe] at hdist
    obtain ⟨z, hzO, hz⟩ := (Metric.infDist_lt_iff hO).1
      (show Metric.infDist (Φ (p + e)) O < c * d + η * d by
        have := mul_pos hη hd0; linarith)
    rw [dist_eq_norm] at hz
    have hlin : ‖Φ (p + e) - p - A *ᵥ e‖ ≤ η * d := by
      have h1 := hb (y := p + e) (by rw [dist_eq_norm, hpe, hdm]; linarith)
      simp only [hΦp, add_sub_cancel_left, LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply] at h1
      rwa [hen] at h1
    have hAe : ‖A *ᵥ e‖ ≤ ‖A‖ * d := by rw [← hen]; exact Matrix.linfty_opNorm_mulVec _ _
    have hzp : ‖z - p‖ ≤ d * R := by
      have e1 : z - p = -(Φ (p + e) - z) + (Φ (p + e) - p - A *ᵥ e) + A *ᵥ e := by abel
      calc ‖z - p‖ ≤ ‖Φ (p + e) - z‖ + ‖Φ (p + e) - p - A *ᵥ e‖ + ‖A *ᵥ e‖ := by
            rw [e1]
            refine (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _ |>.trans ?_)
            rw [norm_neg]
        _ ≤ (|c| * d + η * d) + η * d + ‖A‖ * d := by
            have := hz.le
            have := mul_le_mul_of_nonneg_right (le_abs_self c) hd0.le
            linarith
        _ = d * (|c| + 2 * η + ‖A‖) := by ring
        _ ≤ d * R := mul_le_mul_of_nonneg_left (by rw [hR]; linarith) hd0.le
    have hzρ : ‖z - p‖ < ρ₂ := by
      calc ‖z - p‖ ≤ d * R := hzp
        _ = m₀ / 2 * R := by rw [hdm]
        _ ≤ ρ₂ / (R + 1) / 2 * R := by gcongr
        _ < ρ₂ := by
            rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith
    have hGz := hG z hzO hzρ
    have hsplit : ε • (P *ᵥ (A *ᵥ h)) = P *ᵥ (A *ᵥ e - (Φ (p + e) - p)) +
        P *ᵥ (Φ (p + e) - z) + P *ᵥ (z - p) := by
      rw [← Matrix.mulVec_add, ← Matrix.mulVec_add,
        show A *ᵥ e - (Φ (p + e) - p) + (Φ (p + e) - z) + (z - p) = A *ᵥ e by abel,
        he, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have h1 : ‖P *ᵥ (A *ᵥ e - (Φ (p + e) - p))‖ ≤ ‖P‖ * (η * d) := by
      refine (Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [norm_sub_rev]
      exact hlin
    have h2 : ‖P *ᵥ (Φ (p + e) - z)‖ ≤ ‖P‖ * (|c| * d + η * d) := by
      refine (Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have := mul_le_mul_of_nonneg_right (le_abs_self c) hd0.le
      linarith [hz.le]
    have h3 : ‖P *ᵥ (z - p)‖ ≤ η * (d * R) := hGz.trans (mul_le_mul_of_nonneg_left hzp hη.le)
    have hmain : ε * ‖P *ᵥ (A *ᵥ h)‖ ≤ ε * (‖P‖ * |c| * ‖h‖ + η * Q) := by
      have hnorm : ‖ε • (P *ᵥ (A *ᵥ h))‖ = ε * ‖P *ᵥ (A *ᵥ h)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hε0.le]
      rw [← hnorm, hsplit]
      calc ‖P *ᵥ (A *ᵥ e - (Φ (p + e) - p)) + P *ᵥ (Φ (p + e) - z) + P *ᵥ (z - p)‖
          ≤ ‖P *ᵥ (A *ᵥ e - (Φ (p + e) - p))‖ + ‖P *ᵥ (Φ (p + e) - z)‖ + ‖P *ᵥ (z - p)‖ :=
            (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ ≤ ‖P‖ * (η * d) + ‖P‖ * (|c| * d + η * d) + η * (d * R) := by linarith
        _ = ε * (‖P‖ * |c| * ‖h‖ + η * Q) := by rw [hd, hQ]; ring
    exact le_of_mul_le_mul_left hmain hε0
  by_contra hcon
  push Not at hcon
  set a := ‖P *ᵥ (A *ᵥ h)‖ - ‖P‖ * |c| * ‖h‖ with ha
  have ha0 : 0 < a := by linarith
  set η := min 1 (a / (2 * (Q + 1))) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have h1 := key η hη0 (min_le_left _ _)
  have h2 : η * Q < a := by
    calc η * Q ≤ a / (2 * (Q + 1)) * Q := mul_le_mul_of_nonneg_right (min_le_right _ _) hQ0
      _ < a := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  linarith

/-- The identity matrix has `L∞` operator norm at most `1`. -/
@[tmio T, powerlib_foundation] private theorem norm_one_le :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp

/-- **Necessity: orbital decay at the rate `λ` bounds the powers of the Poincaré Jacobian.** Let
`x_*` be a nonconstant `T`-periodic orbit of `ẋ = f(x)` (`f` of class `C¹`, globally Lipschitz)
and let the solutions from the ball `‖x(0) − p‖ < δ`, `p = x_*(0)`, approach the orbit like
`dist(x(t), x_*(ℝ)) ≤ C e^{−λt} ‖x(0) − p‖`. Then the Poincaré Jacobian
`DΠ(p) = sectionMatrix M f(p)` satisfies `‖DΠ(p)ᵏ‖ ≤ max(‖P‖ |C|, 1) e^{−λkT}` for every `k`,
`P = sectionMatrix 1 f(p)` the projection along `f(p)` onto `f(p)^⊥`. -/
@[tmio T, powerlib_foundation] theorem norm_sectionMatrix_pow_le_of_decay (hf : ContDiff ℝ 1 f)
    (hfK : LipschitzWith K f) {xs : ℝ → Fin n → ℝ} (hxs : ∀ t, HasDerivAt xs (f (xs t)) t)
    {T : ℝ} (hT : 0 < T) (hper : Periodic xs T) (hne : f (xs 0) ≠ 0) {lam δ C : ℝ}
    (hδ : 0 < δ)
    (hdec : ∀ x : ℝ → Fin n → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) →
      ‖x 0 - xs 0‖ < δ → ∀ t, 0 ≤ t →
        Metric.infDist (x t) (range xs) ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖)
    (k : ℕ) :
    ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
      max (‖sectionMatrix 1 (f (xs 0))‖ * |C|) 1 * Real.exp (-(lam * T)) ^ k := by
  set p := xs 0 with hp
  set v := f (xs 0) with hv
  set M := monodromy (variationalMatrix f xs) T 0 with hM
  set S := sectionMatrix M v with hS
  set Pm := sectionMatrix 1 v with hPm
  set q := Real.exp (-(lam * T)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hMv : M *ᵥ v = v := monodromy_mulVec_velocity hf hxs hT hper
  have hcv : v ⬝ᵥ v ≠ 0 := fun h => hne (dotProduct_self_eq_zero.1 h)
  have hPmy : ∀ y, Pm *ᵥ y = y - ((v ⬝ᵥ y) / (v ⬝ᵥ v)) • v := fun y => by
    rw [hPm, sectionMatrix_mulVec, Matrix.one_mulVec]
  have hPmv : Pm *ᵥ v = 0 := by rw [hPmy, div_self hcv, one_smul, sub_self]
  have hSy : ∀ e, S *ᵥ e = Pm *ᵥ (M *ᵥ e) := fun e => by rw [hS, sectionMatrix_mulVec, hPmy]
  have hSk : ∀ k : ℕ, ∀ e, S ^ (k + 1) *ᵥ e = Pm *ᵥ (M ^ (k + 1) *ᵥ e) := by
    intro k
    induction k with
    | zero => intro e; simpa using hSy e
    | succ k ih =>
      intro e
      rw [pow_succ' S, ← Matrix.mulVec_mulVec, ih, hSy, pow_succ' M (k + 1),
        ← Matrix.mulVec_mulVec, hPmy (M ^ (k + 1) *ᵥ e), Matrix.mulVec_sub, Matrix.mulVec_smul,
        hMv, Matrix.mulVec_sub, Matrix.mulVec_smul, hPmv, smul_zero, sub_zero]
  -- the flow over `k` periods and its derivative `Mᵏ`
  set hGc : Continuous (uncurry fun _ : ℝ => f) := hfK.continuous.comp continuous_snd
  set fl := flow (G := fun _ => f) hGc (fun _ => hfK) 0 with hfl
  have hflI : ∀ ξ, IsIntegralCurveOn (fl ξ) (fun _ => f) (Ici 0) :=
    fun ξ => flow_solution hGc (fun _ => hfK) 0 ξ
  have hfl0 : ∀ ξ, fl ξ 0 = ξ := fun ξ => flow_start hGc (fun _ => hfK) 0 ξ
  have hGd : ∀ (t : ℝ) x, DifferentiableAt ℝ ((fun _ : ℝ => f) t) x :=
    fun _ x => (hf.differentiable one_ne_zero) x
  have hD : Continuous fun q : ℝ × (Fin n → ℝ) => fderiv ℝ ((fun _ : ℝ => f) q.1) q.2 :=
    (hf.continuous_fderiv one_ne_zero).comp continuous_snd
  have hxc : Continuous xs := continuous_iff_continuousAt.2 fun t => (hxs t).continuousAt
  have hAc := variationalMatrix_continuous hf hxc
  obtain ⟨MA, hMA⟩ := exists_bound_of_periodic hAc (variationalMatrix_periodic hper) hT
  have hflp : ∀ r, 0 ≤ r → fl p r = xs r := fun r hr =>
    (flow_eq hGc (fun _ => hfK) (ξ := p) (β := xs) rfl
      (fun s _ => (hxs s).hasDerivWithinAt) r ⟨hr, le_rfl⟩).symm
  have hDk : ∀ k : ℕ, HasStrictFDerivAt (fun ξ => fl ξ (k * T))
      (Matrix.toLin' (M ^ k)).toContinuousLinearMap p := fun k => by
    have h := hasStrictFDerivAt_flow hGc hGd hD (fun _ => hfK) (s := 0) (t := k * T)
      (by positivity) (ξ₀ := p) hAc (fun r hr w => by
        rw [variationalMatrix_mulVec]; congr 2; exact (hflp r hr.1).symm)
    have htr := transition_add_nat_mul_period hAc hMA hT.le (variationalMatrix_periodic hper) 0 k
    rw [zero_add] at htr
    rwa [htr] at h
  -- the bound on `P Mᵏ`
  have htan : ∀ η > 0, ∃ ρ > 0, ∀ z ∈ range xs, ‖z - p‖ < ρ → ‖Pm *ᵥ (z - p)‖ ≤ η * ‖z - p‖ :=
    fun η hη => by
      obtain ⟨ρ, hρ, hG⟩ := AndronovWittRate.orbit_tangent hf hxs hT hper hne hPmv hη
      exact ⟨ρ, hρ, fun z ⟨σ, hσ⟩ => hσ ▸ hG σ⟩
  have hB : ∀ (k : ℕ) (h : Fin n → ℝ), ‖Pm *ᵥ (M ^ k *ᵥ h)‖ ≤ ‖Pm‖ * |C| * q ^ k * ‖h‖ := by
    intro k h
    have hqk : Real.exp (-(lam * (k * T))) = q ^ k := by
      rw [hq, ← Real.exp_nat_mul]; ring_nf
    have hflpk : fl p (k * T) = p := by rw [hflp _ (by positivity)]; exact hper.nat_mul_eq k
    have h1 := norm_proj_mulVec_le (range_nonempty xs) (hDk k).hasFDerivAt hflpk hδ
      (c := C * q ^ k) (fun ξ hξ => by
        have h2 := hdec (fl ξ) (hflI ξ) (by rwa [hfl0]) (k * T) (by positivity)
        rwa [hfl0, hqk] at h2) htan h
    rwa [abs_mul, abs_of_pos (pow_pos hq0 k), ← mul_assoc] at h1
  -- the powers of `DΠ(p)`
  have hmax : 0 ≤ max (‖Pm‖ * |C|) 1 := le_max_of_le_right zero_le_one
  rcases k with _ | k
  · rw [pow_zero, pow_zero, mul_one]
    exact norm_one_le.trans (le_max_right _ _)
  · rw [Matrix.linfty_opNorm_eq_opNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    have h := hB (k + 1) y
    rw [← hSk] at h
    refine (show ‖S ^ (k + 1) *ᵥ y‖ ≤ _ from h).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg hq0.le _)) (norm_nonneg _)

/-! ## The criterion -/

/-- **The rate of an Andronov–Witt orbit: attained exactly at a power-bounded Poincaré
Jacobian.** Let `x_*` be a nonconstant `T`-periodic orbit of `ẋ = f(x)` (`f` differentiable,
globally `K`-Lipschitz, `Df` globally `L₂`-Lipschitz), `p = x_*(0)`, and `λ > 0`. The following
are equivalent to `‖DΠ(p)ᵏ‖ ≤ M e^{−λkT}` for some `M` and all `k`
(`DΠ(p) = sectionMatrix M f(p)`): (a) every solution with `‖x(0) − p‖ < δ` has a phase `θ`,
`|θ| ≤ C ‖x(0) − p‖`, with `‖x(t) − x_*(t + θ)‖ ≤ C e^{−λt} ‖x(0) − p‖`; (b) every solution with
`‖x(0) − p‖ < δ` has `dist(x(t), x_*(ℝ)) ≤ C e^{−λt} ‖x(0) − p‖` (for some `δ > 0`, `C`). -/
@[tmio T, powerlib_foundation] theorem boundaryRate_iff (hfd : Differentiable ℝ f)
    (hfK : LipschitzWith K f) (hL : LipschitzWith L₂ (fderiv ℝ f)) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    (hne : f (xs 0) ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    ((∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x : ℝ → Fin n → ℝ,
        IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs 0‖ < δ → ∃ θ : ℝ,
          |θ| ≤ C * ‖x 0 - xs 0‖ ∧
          ∀ t, 0 ≤ t → ‖x t - xs (t + θ)‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖) ↔
      ∃ M₀ : ℝ, ∀ k : ℕ,
        ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
          M₀ * Real.exp (-(lam * T)) ^ k) ∧
    ((∃ δ C : ℝ, 0 < δ ∧ ∀ x : ℝ → Fin n → ℝ,
        IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs 0‖ < δ → ∀ t, 0 ≤ t →
          Metric.infDist (x t) (range xs) ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖) ↔
      ∃ M₀ : ℝ, ∀ k : ℕ,
        ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
          M₀ * Real.exp (-(lam * T)) ^ k) := by
  have hf : ContDiff ℝ 1 f := contDiff_one_iff_fderiv.2 ⟨hfd, hL.continuous⟩
  have hnec : ∀ {δ C : ℝ}, 0 < δ → (∀ x : ℝ → Fin n → ℝ,
      IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs 0‖ < δ → ∀ t, 0 ≤ t →
        Metric.infDist (x t) (range xs) ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖) →
      ∃ M₀ : ℝ, ∀ k : ℕ,
        ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
          M₀ * Real.exp (-(lam * T)) ^ k := fun hδ hdec =>
    ⟨_, norm_sectionMatrix_pow_le_of_decay hf hfK hxs hT hper hne hδ hdec⟩
  -- the phase form gives the orbital form
  have hab : (∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x : ℝ → Fin n → ℝ,
      IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs 0‖ < δ → ∃ θ : ℝ,
        |θ| ≤ C * ‖x 0 - xs 0‖ ∧
        ∀ t, 0 ≤ t → ‖x t - xs (t + θ)‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖) →
      ∃ δ C : ℝ, 0 < δ ∧ ∀ x : ℝ → Fin n → ℝ,
        IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs 0‖ < δ → ∀ t, 0 ≤ t →
          Metric.infDist (x t) (range xs) ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖ := by
    rintro ⟨δ, C, hδ, -, h⟩
    refine ⟨δ, C, hδ, fun x hx hx0 t ht => ?_⟩
    obtain ⟨θ, -, hθ⟩ := h x hx hx0
    calc Metric.infDist (x t) (range xs) ≤ dist (x t) (xs (t + θ)) :=
          Metric.infDist_le_dist_of_mem (mem_range_self _)
      _ = ‖x t - xs (t + θ)‖ := dist_eq_norm _ _
      _ ≤ _ := hθ t ht
  have hsuff : (∃ M₀ : ℝ, ∀ k : ℕ,
      ‖(sectionMatrix (monodromy (variationalMatrix f xs) T 0) (f (xs 0))) ^ k‖ ≤
        M₀ * Real.exp (-(lam * T)) ^ k) → ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x : ℝ → Fin n → ℝ,
      IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs 0‖ < δ → ∃ θ : ℝ,
        |θ| ≤ C * ‖x 0 - xs 0‖ ∧
        ∀ t, 0 ≤ t → ‖x t - xs (t + θ)‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖ :=
    fun ⟨M₀, hM₀⟩ => asymptoticPhase_of_norm_pow_le hfd hfK hL hxs hT hper hlam hM₀
  refine ⟨⟨fun h => ?_, hsuff⟩, ⟨fun ⟨δ, C, hδ, hdec⟩ => hnec hδ hdec, fun h => hab (hsuff h)⟩⟩
  obtain ⟨δ, C, hδ, hdec⟩ := hab h
  exact hnec hδ hdec

/-- **The rate of an Andronov–Witt orbit, spectral form.** Under the hypotheses of
`boundaryRate_iff`, the orbit attracts with asymptotic phase at the rate `λ > 0` (form (a) of
`boundaryRate_iff`) exactly when every eigenvalue of `DΠ(p) = sectionMatrix M f(p)` has modulus
`≤ e^{−λT}` and every eigenvalue `μ` of modulus `e^{−λT}` is semisimple,
`ker (DΠ(p) − μ)² = ker (DΠ(p) − μ)`. At `λ = −log ρ(DΠ(p))/T` this is the semisimplicity of the
eigenvalues of modulus `ρ`. -/
@[tmio T, powerlib_foundation] theorem boundaryRate_iff_spectrum (hfd : Differentiable ℝ f)
    (hfK : LipschitzWith K f) (hL : LipschitzWith L₂ (fderiv ℝ f)) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    (hne : f (xs 0) ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    (∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x : ℝ → Fin n → ℝ,
        IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs 0‖ < δ → ∃ θ : ℝ,
          |θ| ≤ C * ‖x 0 - xs 0‖ ∧
          ∀ t, 0 ≤ t → ‖x t - xs (t + θ)‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖) ↔
      (∀ μ ∈ spectrum ℂ ((sectionMatrix (monodromy (variationalMatrix f xs) T 0)
          (f (xs 0))).map (algebraMap ℝ ℂ)), ‖μ‖ ≤ Real.exp (-(lam * T))) ∧
        ∀ μ ∈ spectrum ℂ ((sectionMatrix (monodromy (variationalMatrix f xs) T 0)
          (f (xs 0))).map (algebraMap ℝ ℂ)), ‖μ‖ = Real.exp (-(lam * T)) →
          ∀ v : Fin n → ℂ, ((sectionMatrix (monodromy (variationalMatrix f xs) T 0)
            (f (xs 0))).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v = 0 →
            ((sectionMatrix (monodromy (variationalMatrix f xs) T 0)
              (f (xs 0))).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0 :=
  (boundaryRate_iff hfd hfK hL hxs hT hper hne hlam).1.trans
    (LTI.exists_norm_pow_le_iff_real _ (Real.exp_pos _))

/-- **The Andronov–Witt theorem at every rate, in the multipliers.** Under the hypotheses of
`boundaryRate_iff`, the orbit attracts with asymptotic phase at the rate `λ > 0` (form (a) of
`boundaryRate_iff`) exactly when the trivial multiplier `1` is a simple root of `χ_M`, every
other multiplier has modulus `≤ e^{−λT}`, and every multiplier `μ` of modulus `e^{−λT}` is
semisimple, `ker (M − μ)² = ker (M − μ)` (over `ℂ`). In particular the boundary rate
`−log ρ/T` (`ρ` the largest modulus of a nontrivial multiplier) is attained exactly when the
multipliers of modulus `ρ` are semisimple. -/
@[tmio T, powerlib_foundation] theorem andronov_witt_boundaryRate (hfd : Differentiable ℝ f)
    (hfK : LipschitzWith K f) (hL : LipschitzWith L₂ (fderiv ℝ f)) {xs : ℝ → Fin n → ℝ}
    (hxs : ∀ t, HasDerivAt xs (f (xs t)) t) {T : ℝ} (hT : 0 < T) (hper : Periodic xs T)
    (hne : f (xs 0) ≠ 0) {lam : ℝ} (hlam : 0 < lam) :
    (∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ x : ℝ → Fin n → ℝ,
        IsIntegralCurveOn x (fun _ => f) (Ici 0) → ‖x 0 - xs 0‖ < δ → ∃ θ : ℝ,
          |θ| ≤ C * ‖x 0 - xs 0‖ ∧
          ∀ t, 0 ≤ t → ‖x t - xs (t + θ)‖ ≤ C * Real.exp (-(lam * t)) * ‖x 0 - xs 0‖) ↔
      (monodromy (variationalMatrix f xs) T 0).charpoly.rootMultiplicity 1 = 1 ∧
        (∀ μ ∈ spectrum ℂ ((monodromy (variationalMatrix f xs) T 0).map (algebraMap ℝ ℂ)),
          μ ≠ 1 → ‖μ‖ ≤ Real.exp (-(lam * T))) ∧
        ∀ μ ∈ spectrum ℂ ((monodromy (variationalMatrix f xs) T 0).map (algebraMap ℝ ℂ)),
          ‖μ‖ = Real.exp (-(lam * T)) → ∀ v : Fin n → ℂ,
            ((monodromy (variationalMatrix f xs) T 0).map (algebraMap ℝ ℂ) - μ • 1) ^ 2 *ᵥ v =
              0 →
            ((monodromy (variationalMatrix f xs) T 0).map (algebraMap ℝ ℂ) - μ • 1) *ᵥ v = 0 := by
  have hf : ContDiff ℝ 1 f := contDiff_one_iff_fderiv.2 ⟨hfd, hL.continuous⟩
  rw [boundaryRate_iff_spectrum hfd hfK hL hxs hT hper hne hlam]
  set v := f (xs 0) with hv
  set M := monodromy (variationalMatrix f xs) T 0 with hM
  set w : Fin n → ℝ := (v ⬝ᵥ v)⁻¹ • (v ᵥ* M) with hw
  set S := sectionMatrix M v with hS
  have hSD : S = M - vecMulVec v w := rfl
  have hMv : M *ᵥ v = v := monodromy_mulVec_velocity hf hxs hT hper
  have hwv : w ⬝ᵥ v = 1 := sectionVec_dotProduct hMv hne
  set ρ := Real.exp (-(lam * T)) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  -- the complexifications
  set Mc := M.map (algebraMap ℝ ℂ) with hMc
  set Sc := S.map (algebraMap ℝ ℂ) with hSc
  set vc : Fin n → ℂ := fun i => (v i : ℂ) with hvc
  have hmapv : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ),
      A.map (algebraMap ℝ ℂ) *ᵥ (fun i => (y i : ℂ)) = fun i => ((A *ᵥ y) i : ℂ) := by
    intro A y; funext i
    simp [Matrix.mulVec, dotProduct]
  have hMcv : Mc *ᵥ vc = (1 : ℂ) • vc := by rw [hMc, hvc, hmapv, hMv, one_smul]
  have hScv : Sc *ᵥ vc = (0 : ℂ) • vc := by
    rw [hSc, hvc, hmapv, zero_smul, hS, (sectionMatrix_maps (M := M) hne).2 hMv]
    funext i; simp
  have hdiff : ∀ x, ∃ c : ℂ, Mc *ᵥ x - Sc *ᵥ x = c • vc := fun x => by
    refine ⟨∑ j, (w j : ℂ) * x j, ?_⟩
    rw [← Matrix.sub_mulVec, hMc, hSc, hSD, Matrix.map_sub _ (map_sub (algebraMap ℝ ℂ)),
      sub_sub_cancel]
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, hvc]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.coe_algebraMap, Complex.ofReal_mul]; ring
  have hss : ∀ μ : ℂ, μ ≠ 1 → μ ≠ 0 →
      ((∀ y : Fin n → ℂ, (Mc - μ • 1) ^ 2 *ᵥ y = 0 → (Mc - μ • 1) *ᵥ y = 0) ↔
        ∀ y : Fin n → ℂ, (Sc - μ • 1) ^ 2 *ᵥ y = 0 → (Sc - μ • 1) *ᵥ y = 0) :=
    fun μ h1 h0 => LTI.semisimple_iff_of_sub_mem_span hMcv hScv hdiff h1 h0
  have hne0 : ∀ μ : ℂ, ‖μ‖ = ρ → μ ≠ 0 := fun μ h h0 => by
    rw [h0, norm_zero] at h; linarith
  have hne1 : ∀ μ : ℂ, ‖μ‖ = ρ → μ ≠ 1 := fun μ h h1 => by
    rw [h1, norm_one] at h; linarith
  constructor
  · rintro ⟨hS1, hS2⟩
    have hSchur : LTI.SchurStable S := fun μ z hz hSz =>
      (hS1 μ (LTI.mem_spectrum_iff_exists_eigvec.2 ⟨z, hz, hSz⟩)).trans_lt hρ1
    have hsimple := ((schurStable_sectionMatrix_iff hMv hne hwv).2.1 hSchur).1
    refine ⟨hsimple, fun μ hμ hμ1 => ?_, fun μ hμ hμρ => ?_⟩
    · rcases eq_or_ne μ 0 with rfl | hμ0
      · rw [norm_zero]; exact hρ0.le
      · exact hS1 μ ((mem_spectrum_deflate_iff hMv hwv hμ0 hμ1).2 hμ)
    · have hμS : μ ∈ spectrum ℂ Sc :=
        (mem_spectrum_deflate_iff hMv hwv (hne0 μ hμρ) (hne1 μ hμρ)).2 hμ
      exact (hss μ (hne1 μ hμρ) (hne0 μ hμρ)).2 (hS2 μ hμS hμρ)
  · rintro ⟨hsimple, hM1, hM2⟩
    refine ⟨fun μ hμ => ?_, fun μ hμ hμρ => ?_⟩
    · rcases eq_or_ne μ 0 with rfl | hμ0
      · rw [norm_zero]; exact hρ0.le
      rcases eq_or_ne μ 1 with rfl | hμ1
      · exfalso
        have hd := (one_mem_spectrum_deflate_iff hMv hwv).1 hμ
        have hM0 : M.charpoly ≠ 0 := (Matrix.charpoly_monic M).ne_zero
        have h2 : 2 ≤ M.charpoly.rootMultiplicity 1 := by
          rw [Polynomial.le_rootMultiplicity_iff hM0, map_one]; exact hd
        omega
      · exact hM1 μ ((mem_spectrum_deflate_iff hMv hwv hμ0 hμ1).1 hμ) hμ1
    · have hμM : μ ∈ spectrum ℂ Mc :=
        (mem_spectrum_deflate_iff hMv hwv (hne0 μ hμρ) (hne1 μ hμρ)).1 hμ
      exact (hss μ (hne1 μ hμρ) (hne0 μ hμρ)).1 (hM2 μ hμM hμρ)

end powerlib.Periodic.AndronovWittBoundaryRate
