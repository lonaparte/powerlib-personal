import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import theorem.Dynamics.State

/-! # Scalar calculus for the stability toolbox

Real-variable calculus used by the Lyapunov, LaSalle and degenerate-equilibrium modules of
`theorem/Dynamics/` and by the equal-area (`theorem/PowerSystem/Synchronous/EqualArea.lean`) and PLL
port-Hamiltonian (`theorem/GridTiedConverter/PLL/PH.lean`) modules.

Scope.
* Foundation results only: no model is fixed here and no behavioural sentence is stated.

Source: library infrastructure (no work-sync note); standard real analysis (Grönwall, mean-value
theorem, Taylor bounds).

Results.
* Interval induction: `forall_mem_Icc_of_local_step` (continuous induction on `[t₀, t₁]` for a
  closed target set), `exists_Icc_mem_of_isOpen` (a continuous curve stays a little while in an
  open set), `exists_first_le` (the first time a continuous function reaches a level: the
  first-exit primitive), `pos_on_Icc_of_propagate` (positivity that propagates along `[a, b]`),
  `forall_Icc_of_forall_Ico` (a closed upper bound on `[a, b)` extends to `b`).
* Monotonicity and mean-value bounds: `monotoneOn_Icc_of_hasDerivAt`, `sub_ge_of_deriv_ge`,
  `sub_le_of_deriv_le`, `deriv_nonpos_of_isMinOn_right`, `eventually_sign_of_hasDerivAt` (the
  sign of a function on each side of a simple zero) and its right-hand case at `0`
  `eventually_pos_of_hasDerivAt`,
  `HasDerivWithinAt.eq_zero_of_eqOn_Icc`.
* Grönwall-type inequalities: `norm_sub_le_gronwallBound_of_fields` (two solutions of fields at
  uniform distance `ε`, the first `K`-Lipschitz, from one state), `le_exp_mul_of_hasDerivWithinAt`
  (linear Grönwall),
  `abs_le_of_sq_le_exp` (square-root-free decay bound), `abs_sub_le_of_abs_deriv_le_exp`
  (an exponentially decaying rate gives a bounded drift), `exists_tendsto_of_abs_deriv_le_exp`
  (and a convergent limit).
* Asymptotic bookkeeping: `eventually_neg_of_isLittleO` / `eventually_pos_of_isLittleO`
  (`g = ∓q + o(q)` with `q > 0` ⇒ `g` has the sign of `∓q`), `eventually_neg_of_le_of_isLittleO`
  (`g ≤ −q + o(q)`), `isBigO_pow_of_tendsto` / `isLittleO_pow_of_tendsto` (powers of a vanishing
  size function), `isBigO_monomial` (a monomial in two `O(s)` functions is `O(s^{i+j})`),
  `isBigO_mul_pow` (`O(s^a) · O(s^b) = O(s^k)`, `k ≤ a + b`), `isBigO_comp_pow` (`g = O(x^k)` at
  `0`, `u = O(s)`, `u → 0` ⇒ `g ∘ u = O(s^k)`), the size `∑ᵢ |(T z)ᵢ|` of a coordinate map `T`
  (`tendsto_sum_abs_coord`: it vanishes where `T` does;
  `coord_isBigO_sum_abs`: every coordinate is `O` of it), `frequently_of_forall_smul` (states on
  a ray accumulate at the origin).
* Taylor remainders at `0`: `one_sub_cos_isBigO` (`1 − cos x = O(x²)`), `sin_sub_self_isBigO`
  (`sin x − x = O(x³)`), `sin_sub_taylor_isBigO` (`sin x − (x − x³/6) = O(x⁴)`),
  `one_sub_cos_sub_isBigO` (`1 − cos x − x²/2 = O(x⁴)`), from Mathlib's
  `Real.sin_bound`, `Real.cos_bound`, `Real.one_sub_sq_div_two_le_cos`.
* `hasDerivAt_mulVec`: a matrix (rectangular, any finite index types, real or complex entries)
  maps a differentiable curve to a differentiable curve, `(M x)' = M x'`.
* `hasDerivAt_toLp`: a coordinate curve read in Euclidean space, `(toLp x)' = toLp x'`.
* `hasDerivAt_matrix_mulVec`: the product rule `(M x)' = M x' + M' x` for a matrix curve
  (entrywise derivative) acting on a vector curve.
* `eq_exp_smul_mul_of_hasDerivAt`: a curve with `ẇ = c w` in a complete normed `ℝ`-algebra is
  `e^{tc} w 0` (integrating-factor uniqueness, read by the matrix, complex and real scalar forms).
* `eq_of_lie_eq_zero_along`: a differentiable `I` with `∇I · f = 0` along one solution on a convex
  time set is constant there.
* `hasFDerivAt_div`: the Fréchet quotient rule `(c/e)' = c'/e − (c/e²) e'` for real `c`, `e` on a
  normed space; `hasDerivAt_quad`: `c₀ + c₁ t + c₂ t²` has derivative `c₁` at `0`.
* `firstIntegral_const`: a differentiable `I` with `∇I · f ≡ 0` is constant along every solution
  segment of `f` (LeanForControl's `antitoneOn_V_comp_traj` applied to `±I`).
-/

noncomputable section
namespace powerlib.Dynamics

/-! ## Interval induction -/

section Induction

open Set Filter Topology Metric
open scoped Pointwise

variable {n : ℕ}
local notation "ℝⁿ" => State n

/-- Continuous induction on `[t₀, t₁]` for a closed target set. -/
@[tmio T, powerlib_foundation] theorem forall_mem_Icc_of_local_step {ψ : ℝ → ℝⁿ} {Ω : Set ℝⁿ}
    {t₀ t₁ : ℝ} (hψ : ContinuousOn ψ (Icc t₀ t₁)) (hΩ : IsClosed Ω) (h0 : ψ t₀ ∈ Ω)
    (hstep : ∀ x ∈ Ico t₀ t₁, ψ x ∈ Ω → ∃ y, x < y ∧ ∀ t ∈ Ioo x y, ψ t ∈ Ω) :
    ∀ t ∈ Icc t₀ t₁, ψ t ∈ Ω := by
  have hs : IsClosed ((ψ ⁻¹' Ω) ∩ Icc t₀ t₁) := by
    rw [inter_comm]
    exact hψ.preimage_isClosed_of_isClosed isClosed_Icc hΩ
  have hsub := hs.Icc_subset_of_forall_mem_nhdsWithin (s := ψ ⁻¹' Ω) h0 (by
    rintro x ⟨hx, hxI⟩
    obtain ⟨y, hxy, hy⟩ := hstep x hxI hx
    exact mem_of_superset (Ioo_mem_nhdsGT hxy) hy)
  exact fun t ht => hsub ht

/-- A curve continuous on `[t₀, t₁]` that is in an open set at `x ∈ [t₀, t₁)` stays in it on
some `[x, y]` with `x < y ≤ t₁`. -/
@[tmio T, powerlib_foundation] theorem exists_Icc_mem_of_isOpen {ψ : ℝ → ℝⁿ} {U : Set ℝⁿ}
    {t₀ t₁ x : ℝ} (hψ : ContinuousOn ψ (Icc t₀ t₁)) (hU : IsOpen U) (hx : x ∈ Ico t₀ t₁)
    (hxU : ψ x ∈ U) : ∃ y, x < y ∧ y ≤ t₁ ∧ ∀ t ∈ Icc x y, ψ t ∈ U := by
  have hIcc : Icc t₀ t₁ ∈ 𝓝[>] x :=
    mem_of_superset (Ioo_mem_nhdsGT hx.2) fun t ht => ⟨hx.1.trans ht.1.le, ht.2.le⟩
  have hpre : ψ ⁻¹' U ∈ 𝓝[>] x :=
    nhdsWithin_le_of_mem hIcc
      ((hψ x (Ico_subset_Icc_self hx)).preimage_mem_nhdsWithin (hU.mem_nhds hxU))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hpre
  have hxu : x < u := hu
  refine ⟨min ((x + u) / 2) t₁, lt_min (by linarith) hx.2, min_le_right _ _, ?_⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · exact hxU
  · apply hsub
    exact ⟨hlt, lt_of_le_of_lt (ht.2.trans (min_le_left _ _)) (by linarith)⟩

end Induction

section Propagate

open Set Filter Topology

/-- **First crossing.** A function continuous on `[a, b]` that is at most `c` somewhere there has
a first such time `T`: `g T ≤ c` and `c < g` on `[a, T)` (the infimum of the closed crossing
set). -/
@[tmio T, powerlib_foundation] theorem exists_first_le {g : ℝ → ℝ} {a b c : ℝ}
    (hg : ContinuousOn g (Icc a b)) (h : ∃ τ ∈ Icc a b, g τ ≤ c) :
    ∃ T ∈ Icc a b, g T ≤ c ∧ ∀ s ∈ Ico a T, c < g s := by
  set S := Icc a b ∩ g ⁻¹' Iic c
  have hS : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hbdd : BddBelow S := ⟨a, fun x hx => hx.1.1⟩
  obtain ⟨hT, hTc⟩ := hS.csInf_mem h hbdd
  refine ⟨sInf S, hT, hTc, fun s hs => ?_⟩
  by_contra hc
  push Not at hc
  exact absurd (csInf_le hbdd ⟨⟨hs.1, hs.2.le.trans hT.2⟩, hc⟩) (not_le.2 hs.2)

/-- If `g` is continuous on `[a, b]`, `g a > 0`, and positivity on `[a, t)` always propagates to
`t`, then `g > 0` on `[a, b]` (`exists_first_le` at the level `0`). -/
@[tmio T, powerlib_foundation] theorem pos_on_Icc_of_propagate {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (ha : 0 < g a)
    (h : ∀ t ∈ Ioc a b, (∀ s ∈ Ico a t, 0 < g s) → 0 < g t) :
    ∀ t ∈ Icc a b, 0 < g t := by
  by_contra hne
  push Not at hne
  obtain ⟨T, hT, hTle, hfirst⟩ := exists_first_le hg hne
  have hTa : a < T := lt_of_le_of_ne hT.1 fun he => by rw [← he] at hTle; linarith
  linarith [h T ⟨hTa, hT.2⟩ hfirst]

/-- A closed upper bound on `[a, b)` extends to `b`. -/
@[tmio T, powerlib_foundation] theorem forall_Icc_of_forall_Ico {F : ℝ → ℝ} {a b B : ℝ} (hab : a < b)
    (hF : ContinuousOn F (Icc a b)) (h : ∀ t ∈ Ico a b, F t ≤ B) : ∀ t ∈ Icc a b, F t ≤ B := by
  have hcl : IsClosed (Icc a b ∩ F ⁻¹' Iic B) :=
    hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsub : Ico a b ⊆ Icc a b ∩ F ⁻¹' Iic B := fun t ht => ⟨Ico_subset_Icc_self ht, h t ht⟩
  have := hcl.closure_subset_iff.mpr hsub
  rw [closure_Ico hab.ne] at this
  exact fun t ht => (this ht).2

/-! ## Monotonicity and mean-value bounds -/

/-- Monotonicity on `[a, b]` from a nonnegative derivative on `(a, b)`. -/
@[tmio T, powerlib_foundation] theorem monotoneOn_Icc_of_hasDerivAt {h h' : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn h (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt h (h' x) x)
    (hnn : ∀ x ∈ Ioo a b, 0 ≤ h' x) : MonotoneOn h (Icc a b) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hc
  · rw [interior_Icc]; exact fun x hx => (hd x hx).hasDerivWithinAt
  · rw [interior_Icc]; exact hnn

/-- Mean-value lower bound on a subinterval: a function with derivative at least `m` inside
`[c, d] ⊆ [a, b]` increases by at least `m (d − c)`. -/
@[tmio T, powerlib_foundation] theorem sub_ge_of_deriv_ge {u u' : ℝ → ℝ} {a b c d m : ℝ} (hcd : c ≤ d)
    (hca : a ≤ c) (hdb : d ≤ b) (hu : ∀ s ∈ Icc a b, HasDerivWithinAt u (u' s) (Icc a b) s)
    (hm : ∀ s ∈ Ioo c d, m ≤ u' s) : m * (d - c) ≤ u d - u c := by
  have hmono : MonotoneOn (fun s => u s - m * s) (Icc c d) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => u' s - m) (convex_Icc _ _)
      (fun s hs => ((hu s ⟨hca.trans hs.1, hs.2.trans hdb⟩).continuousWithinAt.mono
        (Icc_subset_Icc hca hdb)).sub (continuous_const.mul continuous_id).continuousWithinAt)
      (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Icc] at hs
      have h1 := (hu s ⟨hca.trans hs.1.le, hs.2.le.trans hdb⟩).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt hca hs.1) (lt_of_lt_of_le hs.2 hdb))
      exact (h1.fun_sub ((hasDerivAt_id s).const_mul m)).hasDerivWithinAt.congr_deriv (by simp)
    · rw [interior_Icc] at hs
      linarith [hm s hs]
  have := hmono ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩ hcd
  simp only at this
  linarith

/-- Mean-value upper bound on a subinterval. -/
@[tmio T, powerlib_foundation] theorem sub_le_of_deriv_le {u u' : ℝ → ℝ} {a b c d m : ℝ} (hcd : c ≤ d)
    (hca : a ≤ c) (hdb : d ≤ b) (hu : ∀ s ∈ Icc a b, HasDerivWithinAt u (u' s) (Icc a b) s)
    (hm : ∀ s ∈ Ioo c d, u' s ≤ m) : u d - u c ≤ m * (d - c) := by
  have h := sub_ge_of_deriv_ge (u := fun s => -u s) (u' := fun s => -u' s) (m := -m) hcd hca hdb
    (fun s hs => (hu s hs).neg) (fun s hs => by linarith [hm s hs])
  linarith

/-- A function with derivative `d` within `[a, b]` at the right end `b`, where it is minimal on
`[a, b]`, has `d ≤ 0`. -/
@[tmio T, powerlib_foundation] theorem deriv_nonpos_of_isMinOn_right {φ : ℝ → ℝ} {d a b : ℝ} (hab : a < b)
    (hd : HasDerivWithinAt φ d (Icc a b) b) (hmin : ∀ u ∈ Icc a b, φ b ≤ φ u) : d ≤ 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Icc_sdiff_right, nhdsWithin_Ico_eq_nhdsLT hab] at hd
  refine le_of_tendsto hd ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with u hu
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (by linarith [hmin u ⟨hu.1.le, hu.2.le⟩])
    (by linarith [hu.2])

/-- **Sign on each side of a simple zero.** If `g μ₀ = 0` and `g' (μ₀) > 0`, then `g < 0` just
to the left of `μ₀` and `0 < g` just to the right (the slope `g μ / (μ − μ₀)` tends to `g'`). -/
@[tmio T, powerlib_foundation] theorem eventually_sign_of_hasDerivAt {g : ℝ → ℝ} {d μ₀ : ℝ}
    (hd : HasDerivAt g d μ₀) (h0 : g μ₀ = 0) (hpos : 0 < d) :
    (∀ᶠ μ in 𝓝[<] μ₀, g μ < 0) ∧ ∀ᶠ μ in 𝓝[>] μ₀, 0 < g μ := by
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hev := hd.eventually (lt_mem_nhds hpos)
  constructor
  · filter_upwards [hev.filter_mono (nhdsWithin_mono _ fun μ (hμ : μ < μ₀) => ne_of_lt hμ),
      self_mem_nhdsWithin] with μ h hμ
    rw [slope_def_field, h0, sub_zero] at h
    rcases div_pos_iff.mp h with h' | h'
    · exact absurd h'.2 (by simp only [mem_Iio] at hμ; linarith)
    · exact h'.1
  · filter_upwards [hev.filter_mono (nhdsWithin_mono _ fun μ (hμ : μ₀ < μ) => ne_of_gt hμ),
      self_mem_nhdsWithin] with μ h hμ
    rw [slope_def_field, h0, sub_zero] at h
    exact (div_pos_iff_of_pos_right (sub_pos.2 hμ)).mp h

/-- A function vanishing at `0` with positive derivative there is positive just to the right
(`eventually_sign_of_hasDerivAt` at `0`). -/
@[tmio T, powerlib_foundation] theorem eventually_pos_of_hasDerivAt {ψ : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt ψ d 0) (h0 : ψ 0 = 0) (hpos : 0 < d) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ψ t :=
  (eventually_sign_of_hasDerivAt hd h0 hpos).2

end Propagate

/-! ## Grönwall-type scalar inequalities -/

section Gronwall

open Set Filter Topology Metric

/-- A function that is constant on a nontrivial interval `[a, b]` has derivative `0` there. -/
@[tmio T, powerlib_foundation] theorem HasDerivWithinAt.eq_zero_of_eqOn_Icc {F : ℝ → ℝ} {F' a b t c : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b) (hF : HasDerivWithinAt F F' (Icc a b) t)
    (hc : ∀ τ ∈ Icc a b, F τ = c) : F' = 0 := by
  have h0 : HasDerivWithinAt F 0 (Icc a b) t :=
    (hasDerivWithinAt_const t (Icc a b) c).congr (fun τ hτ => hc τ hτ) (hc t ht)
  exact (uniqueDiffOn_Icc hab t ht).eq_deriv _ hF h0

@[tmio T, powerlib_foundation] private theorem hasDerivAt_exp_lin (c t₀ t : ℝ) :
    HasDerivAt (fun τ => Real.exp (c * (τ - t₀))) (c * Real.exp (c * (t - t₀))) t := by
  have h := (Real.hasDerivAt_exp (c * (t - t₀))).comp t
    (((hasDerivAt_id t).sub_const t₀).const_mul c)
  rw [show (fun τ => Real.exp (c * (τ - t₀))) = Real.exp ∘ fun y => c * (id y - t₀) from rfl]
  convert h using 1
  ring

/-- **Grönwall's inequality, linear form.** If `g' ≤ −ρ g` on `[t₀, t₁]`, then
`g t ≤ e^{−ρ (t − t₀)} g t₀` there. -/
@[tmio T, powerlib_foundation] theorem le_exp_mul_of_hasDerivWithinAt {g g' : ℝ → ℝ} {ρ t₀ t₁ : ℝ}
    (hg : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt g (g' t) (Icc t₀ t₁) t)
    (hle : ∀ t ∈ Icc t₀ t₁, g' t ≤ -ρ * g t) :
    ∀ t ∈ Icc t₀ t₁, g t ≤ Real.exp (-ρ * (t - t₀)) * g t₀ := by
  set h : ℝ → ℝ := fun t => Real.exp (ρ * (t - t₀)) * g t with hh
  have hd : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt h
      (ρ * Real.exp (ρ * (t - t₀)) * g t + Real.exp (ρ * (t - t₀)) * g' t) (Icc t₀ t₁) t :=
    fun t ht => ((hasDerivAt_exp_lin ρ t₀ t).hasDerivWithinAt.mul (hg t ht))
  have hanti : AntitoneOn h (Icc t₀ t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousWithinAt) (fun t ht =>
        (hd t (interior_subset ht)).mono interior_subset) (fun t ht => ?_)
    have h1 := hle t (interior_subset ht)
    have h2 := Real.exp_pos (ρ * (t - t₀))
    nlinarith
  intro t ht
  have h1 := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [hh, sub_self, mul_zero, Real.exp_zero, one_mul] at h1
  have h2 : Real.exp (-ρ * (t - t₀)) * Real.exp (ρ * (t - t₀)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h3 := Real.exp_pos (-ρ * (t - t₀))
  calc g t = Real.exp (-ρ * (t - t₀)) * (Real.exp (ρ * (t - t₀)) * g t) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ Real.exp (-ρ * (t - t₀)) * g t₀ := mul_le_mul_of_nonneg_left h1 h3.le

/-- `|x| ≤ (c/λ + λ)/2 · e^{−β s}` whenever `x² ≤ c e^{−2β s}` and `λ > 0` (arithmetic-geometric
mean with the weight `λ e^{−β s}`; no square roots). -/
@[tmio T, powerlib_foundation] theorem abs_le_of_sq_le_exp {x c l β s : ℝ} (hl : 0 < l)
    (hx : x ^ 2 ≤ c * Real.exp (-(2 * β) * s)) :
    |x| ≤ (c / l + l) / 2 * Real.exp (-β * s) := by
  set e := Real.exp (-β * s) with he
  have he0 : 0 < e := Real.exp_pos _
  have he2 : Real.exp (-(2 * β) * s) = e ^ 2 := by
    rw [he, sq, ← Real.exp_add]
    ring_nf
  rw [he2] at hx
  have hw : 0 < l * e := mul_pos hl he0
  have key : 2 * (l * e) * |x| ≤ x ^ 2 + (l * e) ^ 2 := by
    nlinarith [sq_nonneg (|x| - l * e), sq_abs x]
  have key2 : x ^ 2 + (l * e) ^ 2 ≤ (c + l ^ 2) * e ^ 2 := by nlinarith
  have : (c / l + l) / 2 * e = (c + l ^ 2) * e ^ 2 / (2 * (l * e)) := by
    field_simp
  rw [this, le_div_iff₀ (by positivity)]
  nlinarith

/-- **Bounded drift.** If `|θ'| ≤ A e^{−b (t − t₀)}` on `[t₀, t₁]` with `b > 0`, then
`|θ t − θ t₀| ≤ A / b` there. -/
@[tmio T, powerlib_foundation] theorem abs_sub_le_of_abs_deriv_le_exp {θ θ' : ℝ → ℝ} {A b t₀ t₁ : ℝ}
    (hb : 0 < b) (hθ : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt θ (θ' t) (Icc t₀ t₁) t)
    (hle : ∀ t ∈ Icc t₀ t₁, |θ' t| ≤ A * Real.exp (-b * (t - t₀))) :
    ∀ t ∈ Icc t₀ t₁, |θ t - θ t₀| ≤ A / b := by
  intro t ht
  have ht₀ : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, ht.1.trans ht.2⟩
  have hA : 0 ≤ A := by
    have := (abs_nonneg _).trans (hle t₀ ht₀)
    simpa using this
  -- `±θ + (A/b) e^{−b (t − t₀)}` is antitone
  have side : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * (θ t - θ t₀) ≤ A / b := by
    intro σ hσ
    set F : ℝ → ℝ := fun τ => σ * θ τ + A / b * Real.exp (-b * (τ - t₀)) with hF
    have hd : ∀ τ ∈ Icc t₀ t₁, HasDerivWithinAt F
        (σ * θ' τ + A / b * (-b * Real.exp (-b * (τ - t₀)))) (Icc t₀ t₁) τ :=
      fun τ hτ => ((hθ τ hτ).const_mul σ).add
        ((hasDerivAt_exp_lin (-b) t₀ τ).hasDerivWithinAt.const_mul (A / b))
    have hanti : AntitoneOn F (Icc t₀ t₁) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (fun τ hτ => (hd τ hτ).continuousWithinAt) (fun τ hτ =>
          (hd τ (interior_subset hτ)).mono interior_subset) (fun τ hτ => ?_)
      have h1 := hle τ (interior_subset hτ)
      have h2 : σ * θ' τ ≤ |θ' τ| := by
        rcases hσ with rfl | rfl
        · simpa using le_abs_self (θ' τ)
        · simpa using neg_le_abs (θ' τ)
      have h3 : A / b * (-b * Real.exp (-b * (τ - t₀))) = -(A * Real.exp (-b * (τ - t₀))) := by
        field_simp
      rw [h3]
      linarith
    have h1 := hanti ht₀ ht ht.1
    simp only [hF, sub_self, mul_zero, Real.exp_zero, mul_one] at h1
    have h2 : 0 ≤ A / b * Real.exp (-b * (t - t₀)) := by positivity
    linarith
  rw [abs_le]
  constructor
  · have := side (-1) (Or.inr rfl)
    linarith
  · have := side 1 (Or.inl rfl)
    linarith

/-- **Integrable drift converges.** If `|θ'| ≤ A e^{−b (t − t₀)}` on `[t₀, ∞)` with `b > 0`, then
`θ` converges. -/
@[tmio T, powerlib_foundation] theorem exists_tendsto_of_abs_deriv_le_exp {θ θ' : ℝ → ℝ} {A b t₀ : ℝ}
    (hb : 0 < b) (hθ : ∀ t, t₀ ≤ t → HasDerivWithinAt θ (θ' t) (Ici t₀) t)
    (hle : ∀ t, t₀ ≤ t → |θ' t| ≤ A * Real.exp (-b * (t - t₀))) :
    ∃ L : ℝ, Tendsto θ atTop (𝓝 L) := by
  have hbound : ∀ s, t₀ ≤ s → ∀ t, s ≤ t →
      |θ t - θ s| ≤ A * Real.exp (-b * (s - t₀)) / b := by
    intro s hs t hst
    refine abs_sub_le_of_abs_deriv_le_exp (θ' := θ') hb (t₁ := t)
      (fun τ hτ => (hθ τ (hs.trans hτ.1)).mono fun r hr => hs.trans hr.1) (fun τ hτ => ?_)
      t ⟨hst, le_rfl⟩
    have h := hle τ (hs.trans hτ.1)
    have e : Real.exp (-b * (τ - t₀)) =
        Real.exp (-b * (s - t₀)) * Real.exp (-b * (τ - s)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e] at h
    linarith [h]
  have hlim : Tendsto (fun s => A * Real.exp (-b * (s - t₀)) / b) atTop (𝓝 0) := by
    have hexp : Tendsto (fun s => Real.exp (-b * (s - t₀))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_atTop_atTop.2 fun c =>
        ⟨c + t₀, fun s hs => by linarith⟩).const_mul_atTop_of_neg (by linarith))
    simpa using (hexp.const_mul A).div_const b
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hlim.eventually (gt_mem_nhds hε)).and
    (eventually_ge_atTop t₀))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact (hbound N (hN N le_rfl).2 n hn).trans_lt (hN N le_rfl).1

/-- **Grönwall deviation of two fields.** If `f` is `K`-Lipschitz and `‖g z − f z‖ ≤ ε` everywhere,
solutions of `g` and of `f` on `[a, b]` from the same state stay within
`gronwallBound 0 K ε (t − a)` (Mathlib's `dist_le_of_approx_trajectories_ODE`). -/
@[tmio T, powerlib_foundation] theorem norm_sub_le_gronwallBound_of_fields {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → E} {K : NNReal} {ε a b : ℝ}
    (hK : LipschitzWith K f) (hfg : ∀ z, ‖g z - f z‖ ≤ ε) {x y : ℝ → E}
    (hx : IsIntegralCurveOn x (fun _ z => g z) (Icc a b))
    (hy : IsIntegralCurveOn y (fun _ z => f z) (Icc a b)) (h0 : x a = y a) :
    ∀ t ∈ Icc a b, ‖x t - y t‖ ≤ gronwallBound 0 K ε (t - a) := by
  intro t ht
  have h := dist_le_of_approx_trajectories_ODE (v := fun _ => f) (K := K) (εf := ε)
    (εg := 0) (δ := 0) (fun _ => hK) hx.continuousOn
    (fun s hs => (hx s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (fun s _ => by rw [dist_eq_norm]; exact hfg _) hy.continuousOn
    (fun s hs => (hy s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (fun s _ => by simp) (by simp [h0]) t ht
  simpa [dist_eq_norm] using h

end Gronwall

/-! ## Asymptotic bookkeeping -/

section Asymptotic

open Set Filter Topology Metric Asymptotics

/-- `g = −q + o(q)` with `q > 0` eventually forces `g < 0` eventually. -/
@[tmio T, powerlib_foundation] theorem eventually_neg_of_isLittleO {α : Type*} {l : Filter α}
    {g q : α → ℝ} (hq : ∀ᶠ x in l, 0 < q x) (h : (fun x => g x + q x) =o[l] q) :
    ∀ᶠ x in l, g x < 0 := by
  filter_upwards [hq, h.def (by norm_num : (0 : ℝ) < 1 / 2)] with x hqx hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hqx] at hx
  have := le_abs_self (g x + q x)
  linarith

/-- `g = q + o(q)` with `q > 0` eventually forces `g > 0` eventually. -/
@[tmio T, powerlib_foundation] theorem eventually_pos_of_isLittleO {α : Type*} {l : Filter α}
    {g q : α → ℝ} (hq : ∀ᶠ x in l, 0 < q x) (h : (fun x => g x - q x) =o[l] q) :
    ∀ᶠ x in l, 0 < g x := by
  filter_upwards [hq, h.def (by norm_num : (0 : ℝ) < 1 / 2)] with x hqx hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hqx] at hx
  have := neg_abs_le (g x - q x)
  linarith

/-- Higher powers of a vanishing function are small: `s^k = o(s^m)` for `m < k`. -/
@[tmio T, powerlib_foundation] theorem isLittleO_pow_of_tendsto {α : Type*} {l : Filter α}
    {s : α → ℝ} (hs : Tendsto s l (𝓝 0)) {m k : ℕ} (h : m < k) :
    (fun x => s x ^ k) =o[l] fun x => s x ^ m :=
  (isLittleO_pow_pow h).comp_tendsto hs

/-- Higher powers of a vanishing function are bounded by lower ones: `s^k = O(s^m)` for `m ≤ k`. -/
@[tmio T, powerlib_foundation] theorem isBigO_pow_of_tendsto {α : Type*} {l : Filter α}
    {s : α → ℝ} (hs : Tendsto s l (𝓝 0)) {m k : ℕ} (h : m ≤ k) :
    (fun x => s x ^ k) =O[l] fun x => s x ^ m := by
  rcases h.lt_or_eq with h | h
  · exact (isLittleO_pow_of_tendsto hs h).isBigO
  · rw [h]

/-- A monomial in two functions that are `O(s)` is `O(s^{i+j})`. -/
@[tmio T, powerlib_foundation] theorem isBigO_monomial {α : Type*} {l : Filter α} {s u v : α → ℝ}
    (hu : u =O[l] s) (hv : v =O[l] s) (i j : ℕ) :
    (fun x => u x ^ i * v x ^ j) =O[l] fun x => s x ^ (i + j) := by
  have := (hu.pow i).mul (hv.pow j)
  refine this.congr_right fun x => ?_
  rw [pow_add]

/-- A product of an `O(s^a)` and an `O(s^b)` function is `O(s^k)` for `k ≤ a + b`, when the size
`s` vanishes. -/
@[tmio T, powerlib_foundation] theorem isBigO_mul_pow {α : Type*} {l : Filter α}
    {f g s : α → ℝ} (hs : Tendsto s l (𝓝 0)) {a b k : ℕ} (hf : f =O[l] fun x => s x ^ a)
    (hg : g =O[l] fun x => s x ^ b) (hk : k ≤ a + b) :
    (fun x => f x * g x) =O[l] fun x => s x ^ k :=
  ((hf.mul hg).congr_right fun _ => (pow_add _ _ _).symm).trans (isBigO_pow_of_tendsto hs hk)

/-- **Composition with a small argument.** If `g = O(x^k)` at `0` and `u = O(s)` with `u → 0`,
then `g ∘ u = O(s^k)`. -/
@[tmio T, powerlib_foundation] theorem isBigO_comp_pow {α : Type*} {l : Filter α} {g : ℝ → ℝ}
    {u s : α → ℝ} {k : ℕ} (hg : g =O[𝓝 0] fun x => x ^ k) (hu0 : Tendsto u l (𝓝 0))
    (hu : u =O[l] s) : (fun x => g (u x)) =O[l] fun x => s x ^ k :=
  (hg.comp_tendsto hu0).trans (hu.pow k)

/-- The size `∑ᵢ |(T z)ᵢ|` of a coordinate map `T` that vanishes in the limit (e.g. a continuous
linear map at the origin) vanishes. -/
@[tmio T, powerlib_foundation] theorem tendsto_sum_abs_coord {α ι : Type*} [Fintype ι]
    {l : Filter α} {T : α → ι → ℝ} (hT : Tendsto T l (𝓝 0)) :
    Tendsto (fun z => ∑ i, |T z i|) l (𝓝 0) := by
  have h := tendsto_finsetSum (Finset.univ : Finset ι) fun i _ =>
    ((continuous_apply i).tendsto (0 : ι → ℝ)).comp hT |>.abs
  simpa using h

/-- Every coordinate of a coordinate map `T` is `O` of the size `∑ⱼ |(T z)ⱼ|`. -/
@[tmio T, powerlib_foundation] theorem coord_isBigO_sum_abs {α ι : Type*} [Fintype ι]
    {l : Filter α} (T : α → ι → ℝ) (i : ι) :
    (fun z => T z i) =O[l] fun z => ∑ j, |T z j| :=
  IsBigO.of_bound 1 (Eventually.of_forall fun z => by
    have h0 : (0 : ℝ) ≤ ∑ j, |T z j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg h0]
    exact Finset.single_le_sum (f := fun j => |T z j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i))

/-- A sign estimate `g ≤ −q + R` with `R = o(q)` and `q > 0` forces `g < 0` eventually. -/
@[tmio T, powerlib_foundation] theorem eventually_neg_of_le_of_isLittleO {α : Type*} {l : Filter α}
    {g q R : α → ℝ} (hq : ∀ᶠ x in l, 0 < q x) (hle : ∀ᶠ x in l, g x ≤ -q x + R x)
    (hR : R =o[l] q) : ∀ᶠ x in l, g x < 0 := by
  filter_upwards [hq, hle, hR.def (by norm_num : (0 : ℝ) < 1 / 2)] with x hqx hgx hRx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hqx] at hRx
  have := le_abs_self (R x)
  linarith

/-- States along a ray `t • d`, `t > 0`, accumulate at the origin. -/
@[tmio T, powerlib_foundation] theorem frequently_of_forall_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (d : E) {P : E → Prop} (h : ∀ t : ℝ, 0 < t → P (t • d)) :
    ∃ᶠ z in 𝓝 (0 : E), P z := by
  rw [Filter.frequently_iff]
  intro U hU
  have hc : Tendsto (fun t : ℝ => t • d) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • d) (𝓝 0) (𝓝 ((0 : ℝ) • d)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, htU, ht⟩ := ((hc.eventually hU).and self_mem_nhdsWithin).exists
  exact ⟨t • d, htU, h t ht⟩

/-! ## Taylor remainders of `sin` and `cos` at `0` -/

/-- `1 − cos x = O(x²)`. -/
@[tmio T, powerlib_foundation] theorem one_sub_cos_isBigO :
    (fun x : ℝ => 1 - Real.cos x) =O[𝓝 0] fun x => x ^ 2 := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
  have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 := Real.cos_le_one x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (sq_nonneg x)]
  nlinarith [sq_nonneg x]

/-- `sin x − x = O(x³)`. -/
@[tmio T, powerlib_foundation] theorem sin_sub_self_isBigO :
    (fun x : ℝ => Real.sin x - x) =O[𝓝 0] fun x => x ^ 3 := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  have hb := Real.sin_bound hx.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, one_mul]
  have h5 : |x| ^ 5 ≤ |x| ^ 3 := pow_le_pow_of_le_one (abs_nonneg _) hx.le (by norm_num)
  have h3 : |x ^ 3 / 6| = |x| ^ 3 / 6 := by rw [abs_div, abs_pow]; norm_num
  calc |Real.sin x - x| = |(Real.sin x - (x - x ^ 3 / 6)) - x ^ 3 / 6| := by ring_nf
    _ ≤ |Real.sin x - (x - x ^ 3 / 6)| + |x ^ 3 / 6| := abs_sub _ _
    _ ≤ |x| ^ 3 := by
        have h0 : 0 ≤ |x| ^ 3 := by positivity
        rw [h3]; linarith

/-- `sin x − (x − x³/6) = O(x⁴)`. -/
@[tmio T, powerlib_foundation] theorem sin_sub_taylor_isBigO :
    (fun x : ℝ => Real.sin x - (x - x ^ 3 / 6)) =O[𝓝 0] fun x => x ^ 4 := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  have hb := Real.sin_bound hx.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, one_mul]
  have h5 : |x| ^ 5 ≤ |x| ^ 4 := pow_le_pow_of_le_one (abs_nonneg _) hx.le (by norm_num)
  have h4 : 0 ≤ |x| ^ 4 := by positivity
  linarith

/-- `1 − cos x − x²/2 = O(x⁴)`. -/
@[tmio T, powerlib_foundation] theorem one_sub_cos_sub_isBigO :
    (fun x : ℝ => 1 - Real.cos x - x ^ 2 / 2) =O[𝓝 0] fun x => x ^ 4 := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  have hb := Real.cos_bound hx.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, one_mul]
  have : |1 - Real.cos x - x ^ 2 / 2| = |Real.cos x - (1 - x ^ 2 / 2)| := by
    rw [← abs_neg]; ring_nf
  rw [this]
  have h4 : 0 ≤ |x| ^ 4 := by positivity
  linarith

end Asymptotic

/-! ## Curves through a matrix -/

open Matrix in
/-- A matrix maps a differentiable curve to a differentiable curve: `(M x)' = M x'` (rectangular
`M`, any finite index types, entries in any normed `ℝ`-algebra such as `ℝ` or `ℂ`). -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_mulVec {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ]
    [NormedRing 𝕜] [NormedAlgebra ℝ 𝕜] (M : Matrix ι κ 𝕜) {x : ℝ → κ → 𝕜} {x' : κ → 𝕜} {t : ℝ}
    (hx : HasDerivAt x x' t) : HasDerivAt (fun s => M *ᵥ x s) (M *ᵥ x') t := by
  refine hasDerivAt_pi.2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_pi.1 hx k).const_mul _

/-! ## Fréchet quotient rule -/

/-- Quotient rule for the Fréchet derivative of a real quotient `c/e` on a normed space (Mathlib
states it for `HasDerivAt` only): `(c/e)' = c'/e − (c/e²) e'`. -/
@[tmio T, powerlib_foundation] theorem hasFDerivAt_div {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {c e : E → ℝ} {c' e' : E →L[ℝ] ℝ} {x : E} (hc : HasFDerivAt c c' x)
    (he : HasFDerivAt e e' x) (hx : e x ≠ 0) :
    HasFDerivAt (fun y => c y / e y) ((e x)⁻¹ • c' - (c x / e x ^ 2) • e') x := by
  have h := hc.mul ((hasFDerivAt_inv hx).comp x he)
  convert h using 1
  · funext y; simp [div_eq_mul_inv]
  · ext v
    simp
    field_simp
    ring

/-- The derivative at `0` of a quadratic `c₀ + c₁ t + c₂ t²` is `c₁`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_quad (c0 c1 c2 : ℝ) :
    HasDerivAt (fun t : ℝ => c0 + c1 * t + c2 * t ^ 2) c1 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_mul c1).const_add c0).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul c2)
  convert h using 1
  · funext t; simp
  · simp

open Matrix in
/-- **Product rule for a matrix curve acting on a vector curve** (entrywise matrix derivative):
`(M x)' = M x' + M' x`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_matrix_mulVec {ι κ : Type*} [Fintype ι]
    [Fintype κ] {M : ℝ → Matrix ι κ ℝ} {M' : Matrix ι κ ℝ} {x : ℝ → κ → ℝ} {x' : κ → ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => M s *ᵥ x s) (M t *ᵥ x' + M' *ᵥ x t) t := by
  refine hasDerivAt_pi.2 fun i => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hM i j).mul (hasDerivAt_pi.1 hx j)
  simp only [mulVec, dotProduct, Pi.add_apply, ← Finset.sum_add_distrib]
  convert h using 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A coordinate curve read in Euclidean space: `(toLp x)' = toLp x'` (any finite index type). -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_toLp {ι : Type*} [Fintype ι] {x : ℝ → ι → ℝ}
    {x' : ι → ℝ} {t : ℝ} (h : HasDerivAt x x' t) :
    HasDerivAt (fun s => WithLp.toLp 2 (x s)) (WithLp.toLp 2 x') t :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t h

/-! ## Linear growth in a Banach algebra -/

/-- **Integrating-factor uniqueness**: a curve with `ẇ = c w` in a complete normed `ℝ`-algebra is
`w t = e^{t c} w 0` (matrices, `ℂ`, `ℝ`). -/
@[tmio T, powerlib_foundation] theorem eq_exp_smul_mul_of_hasDerivAt {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {c : 𝔸} {w : ℝ → 𝔸}
    (hw : ∀ t, HasDerivAt w (c * w t) t) (t : ℝ) : w t = NormedSpace.exp (t • c) * w 0 := by
  set G : ℝ → 𝔸 := fun s => NormedSpace.exp ((t - s) • c) * w s with hG
  have hd : ∀ s, HasDerivAt G 0 s := by
    intro s
    have he := hasDerivAt_exp_smul_const (𝕂 := ℝ) c (t - s)
    refine ((he.scomp s ((hasDerivAt_id s).const_sub t)).mul (hw s)).congr_deriv ?_
    rw [Function.comp_apply, neg_one_smul, neg_mul, mul_assoc, neg_add_cancel]
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simpa [hG, NormedSpace.exp_zero] using h

/-! ## First integrals -/

/-- **A first integral along one solution.** A differentiable `I` whose derivative along a
solution of `f` vanishes on a convex time set `s` is constant on `s` (LeanForControl's
`antitoneOn_V_comp_traj` applied to `±I`). -/
@[tmio T, powerlib_foundation] theorem eq_of_lie_eq_zero_along {n : ℕ} {f : State n → State n}
    {I : State n → ℝ} (hI : Differentiable ℝ I) {φ : ℝ → State n} {s : Set ℝ} (hs : Convex ℝ s)
    (hφ : IsIntegralCurveOn φ (fun _ x => f x) s)
    (h0 : ∀ t ∈ s, fderiv ℝ I (φ t) (f (φ t)) = 0) {a t : ℝ} (ha : a ∈ s) (ht : t ∈ s)
    (hat : a ≤ t) : I (φ t) = I (φ a) := by
  have h1 := antitoneOn_V_comp_traj hI hI.continuous hs hφ
    (fun u hu => (h0 u (interior_subset hu)).le) ha ht hat
  have hneg : Differentiable ℝ (fun x => -I x) := hI.neg
  have h2 := antitoneOn_V_comp_traj hneg hneg.continuous hs hφ
    (fun u hu => by rw [fderiv_fun_neg, _root_.neg_apply, h0 u (interior_subset hu), neg_zero])
    ha ht hat
  simp only [Function.comp_apply] at h1 h2
  linarith

/-- A differentiable `I` with `∇I · f ≡ 0` is constant along every solution segment of `f`
(generic: any field, any differentiable `I`; `eq_of_lie_eq_zero_along` on `[a, b]`). -/
@[tmio T, powerlib_foundation] theorem firstIntegral_const {n : ℕ} {f : State n → State n}
    {I : State n → ℝ} (hI : Differentiable ℝ I) (h0 : ∀ x, fderiv ℝ I x (f x) = 0)
    {φ : ℝ → State n} {a b : ℝ} (hφ : IsTrajectoryOn φ f a b) :
    ∀ t ∈ Set.Icc a b, I (φ t) = I (φ a) := fun _ ht =>
  eq_of_lie_eq_zero_along hI (convex_Icc a b) hφ (fun u _ => h0 (φ u))
    ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1

end powerlib.Dynamics
