import theorem.Map.StrongResonanceFastCurveGeneralSmooth

/-! # Strong resonance `1:4`: the fast curve is `C^∞` on one interval `[0, r₀)`

`theorem/Map/StrongResonanceFastCurveGeneralSmooth.lean` gives, for `F` of class `C^∞`, a fast
curve that is `Cᵏ` on `[0, r_k)` for every `k`, with radii that may shrink with `k`. This module
removes the dependence on `k`.

* **Orbits of a decreasing map** (`exists_iterate_lt`): if `R` is continuous on `(0, r₀)` and
  `0 < R x < x` there, every orbit enters `(0, ε)` for each `ε > 0`.
* **From germs to an interval** (`contDiffOn_infty_of_germs`): let `φ` be an invariant graph of a
  Möbius chart `φ (ρ) (1 + r² α) = φ r + r² β₁` with `ρ = r + r³ α ∈ (0, r)` and `C^∞` data, and
  let `φ` be `Cᵏ` on some `[0, η_k)` for every `k`. Then `φ` is `C^∞` on one `[0, r₀)`. Proof:
  near `x ∈ (0, r₀)` the graph solves `G (r, φ r) = 0` with
  `G (r, u) = φ (r + r³ α) (1 + r² α) − u − r² β₁`, `∂ᵤG = −1 + O(r)`; if `φ` is `Cᵏ` near
  `ρ (x, φ x)`, then `G` is `Cᵏ` near `(x, φ x)` and the implicit function theorem
  (`StrongResonanceFastCurveHigher.contDiffAt_of_implicit`) makes `φ` `Cᵏ` at `x`; the orbit of
  `x` reaches `[0, η_k)` after finitely many steps.
* **`resonance14_fast_curve_smooth_interval`**: in the setting of `resonance14_fast_curve` with
  `F` of class `C^∞`, every fast curve is `C^∞` on some `[0, r₀)`.

Scope.
* Generic in the chart; the `1:4` application uses the chart of `F⁴`
  (`StrongResonanceFastCurveGeneral.resonance14_fast_curve_invariant`).
* Generic; nothing here describes a physical system (foundation).

Source: wave-17 brief K2 (the general-remainder `C^∞` theorem); Baldomá, Fontich and Martín,
*Invariant manifolds of parabolic fixed points* I, II, J. Differential Equations 268 (2020).

Results.
* `exists_iterate_lt` — orbits of a continuous decreasing map tend to `0`.
* `contDiffOn_infty_of_germs` — `Cᵏ` germs at `0` for all `k` give `C^∞` on one interval.
* **`resonance14_fast_curve_smooth_interval`** — the `1:4` fast curve is `C^∞` on `[0, r₀)`.

Corrections.
None: an extension of `theorem/Map/StrongResonanceFastCurveGeneralSmooth.lean`.

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

open Asymptotics
open scoped ContDiff

namespace powerlib.Map.StrongResonanceFastCurveGeneralSmoothInterval

open Filter Topology Set ComplexConjugate StrongResonanceBoundary StrongResonanceFastCurve
  StrongResonanceFastCurveHigher StrongResonanceFastCurveGeneral
  StrongResonanceFastCurveGeneralSmooth ParabolicInvariantGraph

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- **Orbits of a decreasing map.** If `R` is continuous on `(0, r₀)` with `0 < R x < x` there,
then every orbit of a point of `(0, r₀)` enters `(0, ε)`. -/
@[tmio T, powerlib_foundation] theorem exists_iterate_lt {R : ℝ → ℝ} {r₀ : ℝ}
    (hRc : ContinuousOn R (Ioo 0 r₀)) (hRI : ∀ x ∈ Ioo 0 r₀, 0 < R x ∧ R x < x)
    {x : ℝ} (hx : x ∈ Ioo 0 r₀) {ε : ℝ} (hε : 0 < ε) : ∃ j : ℕ, R^[j] x < ε := by
  have hmem : ∀ j : ℕ, R^[j] x ∈ Ioo 0 r₀ := by
    intro j
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(hRI _ ih).1, lt_trans (hRI _ ih).2 ih.2⟩
  have hdec : ∀ j : ℕ, R^[j + 1] x < R^[j] x := fun j => by
    rw [Function.iterate_succ_apply']; exact (hRI _ (hmem j)).2
  have hanti : Antitone fun j => R^[j] x := antitone_nat_of_succ_le fun j => (hdec j).le
  have hbdd : BddBelow (range fun j => R^[j] x) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact (hmem j).1.le⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ j, R^[j] x with hL
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  have hεL : ε ≤ L := le_ciInf hcon
  have hLx : L ≤ x := by
    have := ciInf_le hbdd 0
    simpa using this
  have hLI : L ∈ Ioo 0 r₀ := ⟨lt_of_lt_of_le hε hεL, lt_of_le_of_lt hLx hx.2⟩
  have h1 : Tendsto (fun j => R^[j + 1] x) atTop (𝓝 (R L)) := by
    have hRL : ContinuousAt R L := hRc.continuousAt (isOpen_Ioo.mem_nhds hLI)
    have := hRL.tendsto.comp hlim
    refine this.congr fun j => ?_
    simp only [Function.comp_apply]
    rw [Function.iterate_succ_apply']
  have h2 : Tendsto (fun j => R^[j + 1] x) atTop (𝓝 L) := hlim.comp (tendsto_add_atTop_nat 1)
  have := tendsto_nhds_unique h1 h2
  linarith [(hRI L hLI).2]

set_option maxHeartbeats 2000000 in
/-- **From `Cᵏ` germs at `0` to `C^∞` on one interval.** Let `α`, `β₁` be `C^∞`, `φ` continuous
on `[0, r₁)` with `φ 0 = 0`, and on `(0, r₁)` let `ρ = r + r³ α (r, φ r) ∈ (0, r)` and
`φ (ρ) (1 + r² α (r, φ r)) = φ r + r² β₁ (r, φ r)`. If `φ` is `Cᵏ` on some `[0, η_k)` for every
`k`, then `φ` is `C^∞` on some `[0, r₀)`. -/
@[tmio T, powerlib_foundation] theorem contDiffOn_infty_of_germs {α β₁ : ℝ × ℝ → ℝ}
    {φ : ℝ → ℝ} {r₁ : ℝ} (hα : ContDiff ℝ ∞ α) (hβ₁ : ContDiff ℝ ∞ β₁) (hr₁ : 0 < r₁)
    (hφc : ContinuousOn φ (Ico 0 r₁)) (hφ0 : φ 0 = 0)
    (hinv : ∀ r ∈ Ioo 0 r₁, 0 < r + r ^ 3 * α (r, φ r) ∧ r + r ^ 3 * α (r, φ r) < r ∧
      φ (r + r ^ 3 * α (r, φ r)) * (1 + r ^ 2 * α (r, φ r)) = φ r + r ^ 2 * β₁ (r, φ r))
    (hk : ∀ k : ℕ, ∃ η, 0 < η ∧ ContDiffOn ℝ k φ (Ico 0 η)) :
    ∃ r₀, 0 < r₀ ∧ r₀ ≤ r₁ ∧ ContDiffOn ℝ ∞ φ (Ico 0 r₀) := by
  have hα1 : ContDiff ℝ 1 α := by exact_mod_cast contDiff_infty.1 hα 1
  have hβ1 : ContDiff ℝ 1 β₁ := by exact_mod_cast contDiff_infty.1 hβ₁ 1
  have hαd : Differentiable ℝ α := hα1.differentiable one_ne_zero
  have hβd : Differentiable ℝ β₁ := hβ1.differentiable one_ne_zero
  -- the `C¹` germ and the bound of `φ'`
  obtain ⟨η₁, hη₁, hC1⟩ := hk 1
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, ∀ t ∈ Ioo 0 (η₁ / 2), |deriv φ t| ≤ C₁ := by
    have hcont := hC1.continuousOn_derivWithin (uniqueDiffOn_Ico 0 η₁) (by norm_num)
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc 0 (η₁ / 2))).exists_bound_of_continuousOn
      (hcont.mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
    refine ⟨C, fun t ht => ?_⟩
    have hnh : Ico 0 η₁ ∈ 𝓝 t := Ico_mem_nhds ht.1 (by linarith [ht.2])
    have := hC t ⟨ht.1.le, ht.2.le⟩
    rwa [derivWithin_of_mem_nhds hnh, Real.norm_eq_abs] at this
  have hφdiff : ∀ t ∈ Ioo 0 η₁, DifferentiableAt ℝ φ t := fun t ht =>
    (hC1.contDiffAt (Ico_mem_nhds ht.1 ht.2)).differentiableAt (by norm_num)
  -- bounds of the chart on the unit box
  obtain ⟨M, hM⟩ : ∃ M, ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      |α p| ≤ M ∧ |pv α p| ≤ M ∧ |pv β₁ p| ≤ M := by
    have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨A₁, hA₁⟩ := hK.exists_bound_of_continuousOn hα1.continuous.continuousOn
    obtain ⟨A₂, hA₂⟩ := hK.exists_bound_of_continuousOn
      (contDiff_pv (n := 0) hα1 (by norm_num)).continuous.continuousOn
    obtain ⟨A₃, hA₃⟩ := hK.exists_bound_of_continuousOn
      (contDiff_pv (n := 0) hβ1 (by norm_num)).continuous.continuousOn
    refine ⟨max A₁ (max A₂ A₃), fun p hp => ⟨?_, ?_, ?_⟩⟩
    · exact le_trans (by simpa using hA₁ p hp) (le_max_left _ _)
    · exact le_trans (by simpa using hA₂ p hp) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (by simpa using hA₃ p hp) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM (0, 0) ⟨⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩⟩).1
  -- continuity of `φ` at `0`
  obtain ⟨t₀, ht₀, hφ1⟩ : ∃ t₀ > 0, ∀ r ∈ Ico 0 r₁, r < t₀ → |φ r| < 1 := by
    have := hφc 0 ⟨le_rfl, hr₁⟩
    rw [Metric.continuousWithinAt_iff] at this
    obtain ⟨t, ht, h⟩ := this 1 one_pos
    refine ⟨t, ht, fun r hr hrt => ?_⟩
    have := h hr (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; exact hrt)
    rwa [Real.dist_eq, hφ0, sub_zero] at this
  -- the radius
  set S := |C₁| * M * (1 + M) + 2 * M + 1 with hS
  have hS1 : 1 ≤ S := by
    have : 0 ≤ |C₁| * M * (1 + M) := by positivity
    linarith
  set r₀ := min (min (η₁ / 2) r₁) (min t₀ (min 1 (1 / (2 * S)))) with hr₀
  have hr₀0 : 0 < r₀ := lt_min (lt_min (by positivity) hr₁)
    (lt_min ht₀ (lt_min one_pos (by positivity)))
  have hr₀η : r₀ ≤ η₁ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr₀r₁ : r₀ ≤ r₁ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr₀t : r₀ ≤ t₀ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr₀1 : r₀ ≤ 1 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr₀S : 2 * S * r₀ ≤ 1 := by
    have : r₀ ≤ 1 / (2 * S) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hI : ∀ x ∈ Ioo 0 r₀, x ∈ Ioo 0 r₁ ∧ x ∈ Ioo 0 (η₁ / 2) ∧ |φ x| ≤ 1 ∧ x ≤ 1 := by
    intro x hx
    have hxr₁ : x < r₁ := lt_of_lt_of_le hx.2 hr₀r₁
    exact ⟨⟨hx.1, hxr₁⟩, ⟨hx.1, lt_of_lt_of_le hx.2 hr₀η⟩,
      (hφ1 x ⟨hx.1.le, hxr₁⟩ (lt_of_lt_of_le hx.2 hr₀t)).le, by linarith [hx.2]⟩
  -- the base map
  set R : ℝ → ℝ := fun r => r + r ^ 3 * α (r, φ r) with hR
  have hRI : ∀ x ∈ Ioo 0 r₀, 0 < R x ∧ R x < x := fun x hx =>
    ⟨(hinv x (hI x hx).1).1, (hinv x (hI x hx).1).2.1⟩
  have hRI' : ∀ x ∈ Ioo 0 r₀, R x ∈ Ioo 0 r₀ := fun x hx =>
    ⟨(hRI x hx).1, lt_trans (hRI x hx).2 hx.2⟩
  have hRc : ContinuousOn R (Ioo 0 r₀) := by
    have hφc' : ContinuousOn φ (Ioo 0 r₀) := hφc.mono fun x hx => ⟨hx.1.le, (hI x hx).1.2⟩
    exact continuousOn_id.add ((continuousOn_id.pow 3).mul
      (hα1.continuous.comp_continuousOn (continuousOn_id.prodMk hφc')))
  -- the implicit equation
  set G : ℝ × ℝ → ℝ := fun p => φ (p.1 + p.1 ^ 3 * α p) * (1 + p.1 ^ 2 * α p) - p.2 -
    p.1 ^ 2 * β₁ p with hG
  have hGz : ∀ r ∈ Ioo 0 r₁, G (r, φ r) = 0 := fun r hr => by
    simp only [hG]; rw [(hinv r hr).2.2]; ring
  have hGd : ∀ x ∈ Ioo 0 r₀, deriv (fun u => G (x, u)) (φ x) ≠ 0 := by
    intro x hx
    obtain ⟨hx₁, hxη, hφx, hx1⟩ := hI x hx
    have hx0 : 0 < x := hx.1
    have hRx := hRI' x hx
    have hRxη : R x ∈ Ioo 0 (η₁ / 2) := (hI _ hRx).2.1
    have hφR : |φ (R x)| ≤ 1 := (hI _ hRx).2.2.1
    have hdφ : |deriv φ (R x)| ≤ C₁ := hC₁ _ hRxη
    have hbox := hM (x, φ x) ⟨⟨by linarith [hx.1], hx1⟩, abs_le.1 hφx⟩
    obtain ⟨hαb, hpαb, hpβb⟩ := hbox
    have hρd : HasDerivAt (fun u => x + x ^ 3 * α (x, u)) (x ^ 3 * pv α (x, φ x)) (φ x) :=
      ((hasDerivAt_pv (hαd _)).const_mul (x ^ 3)).const_add x
    have hφρ : HasDerivAt (fun u => φ (x + x ^ 3 * α (x, u)))
        (deriv φ (R x) * (x ^ 3 * pv α (x, φ x))) (φ x) :=
      ((hφdiff _ ⟨hRxη.1, by linarith [hRxη.2]⟩).hasDerivAt).comp (φ x) hρd
    have hA : HasDerivAt (fun u => 1 + x ^ 2 * α (x, u)) (x ^ 2 * pv α (x, φ x)) (φ x) :=
      ((hasDerivAt_pv (hαd _)).const_mul (x ^ 2)).const_add 1
    have hB : HasDerivAt (fun u => x ^ 2 * β₁ (x, u)) (x ^ 2 * pv β₁ (x, φ x)) (φ x) :=
      (hasDerivAt_pv (hβd _)).const_mul (x ^ 2)
    have hD := ((hφρ.mul hA).sub (hasDerivAt_id' (φ x))).sub hB
    have hDe : deriv (fun u => G (x, u)) (φ x) =
        deriv φ (R x) * (x ^ 3 * pv α (x, φ x)) * (1 + x ^ 2 * α (x, φ x)) +
          φ (R x) * (x ^ 2 * pv α (x, φ x)) - 1 - x ^ 2 * pv β₁ (x, φ x) := hD.deriv
    rw [hDe]
    -- `|D + 1| ≤ S x ≤ 1/2`
    have hx2 : x ^ 2 ≤ x := by nlinarith [hx.1]
    have hx3 : x ^ 3 ≤ x := by nlinarith [hx.1]
    have t1 : |deriv φ (R x) * (x ^ 3 * pv α (x, φ x)) * (1 + x ^ 2 * α (x, φ x))| ≤
        |C₁| * (x * M) * (1 + M) := by
      simp only [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ x ^ 3)]
      have u1 : |deriv φ (R x)| ≤ |C₁| := le_trans hdφ (le_abs_self _)
      have u2 : x ^ 3 * |pv α (x, φ x)| ≤ x * M :=
        mul_le_mul hx3 hpαb (abs_nonneg _) hx.1.le
      have u3 : |1 + x ^ 2 * α (x, φ x)| ≤ 1 + M := by
        have h := abs_add_le (1 : ℝ) (x ^ 2 * α (x, φ x))
        rw [abs_one, abs_mul, abs_of_nonneg (sq_nonneg x)] at h
        have : x ^ 2 * |α (x, φ x)| ≤ M := by nlinarith [abs_nonneg (α (x, φ x))]
        linarith
      exact mul_le_mul (mul_le_mul u1 u2 (by positivity) (abs_nonneg _)) u3 (abs_nonneg _)
        (by positivity)
    have t2 : |φ (R x) * (x ^ 2 * pv α (x, φ x))| ≤ x * M := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x)]
      have : x ^ 2 * |pv α (x, φ x)| ≤ x * M := mul_le_mul hx2 hpαb (abs_nonneg _) hx.1.le
      nlinarith [abs_nonneg (φ (R x)), mul_nonneg hx.1.le hM0]
    have t3 : |x ^ 2 * pv β₁ (x, φ x)| ≤ x * M := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
      exact mul_le_mul hx2 hpβb (abs_nonneg _) hx.1.le
    have hsum : |C₁| * (x * M) * (1 + M) + x * M + x * M ≤ S * x := by
      rw [hS]; nlinarith [hx.1]
    have hSx : S * x ≤ 1 / 2 := by nlinarith [hx.2]
    intro h0
    have := abs_add_le (deriv φ (R x) * (x ^ 3 * pv α (x, φ x)) * (1 + x ^ 2 * α (x, φ x)))
      (φ (R x) * (x ^ 2 * pv α (x, φ x)))
    have h1 : |deriv φ (R x) * (x ^ 3 * pv α (x, φ x)) * (1 + x ^ 2 * α (x, φ x)) +
        φ (R x) * (x ^ 2 * pv α (x, φ x)) - x ^ 2 * pv β₁ (x, φ x)| ≤ 1 / 2 := by
      have := abs_sub (deriv φ (R x) * (x ^ 3 * pv α (x, φ x)) * (1 + x ^ 2 * α (x, φ x)) +
        φ (R x) * (x ^ 2 * pv α (x, φ x))) (x ^ 2 * pv β₁ (x, φ x))
      linarith
    have h2 : deriv φ (R x) * (x ^ 3 * pv α (x, φ x)) * (1 + x ^ 2 * α (x, φ x)) +
        φ (R x) * (x ^ 2 * pv α (x, φ x)) - x ^ 2 * pv β₁ (x, φ x) = 1 := by linarith
    rw [h2] at h1
    norm_num at h1
  -- `Cⁿ` at every point of `(0, r₀)`
  have hpt : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ Ioo 0 r₀, ContDiffAt ℝ n φ x := by
    intro n hn
    obtain ⟨ηn, hηn, hCn⟩ := hk n
    have P : ∀ j : ℕ, ∀ x ∈ Ioo 0 r₀, R^[j] x < ηn → ContDiffAt ℝ n φ x := by
      intro j
      induction j with
      | zero => intro x hx hlt; exact hCn.contDiffAt (Ico_mem_nhds hx.1 hlt)
      | succ j ih =>
        intro x hx hlt
        have h1 : ContDiffAt ℝ n φ (R x) :=
          ih (R x) (hRI' x hx) (by rwa [← Function.iterate_succ_apply])
        have hαn : ContDiff ℝ n α := contDiff_infty.1 hα n
        have hβn : ContDiff ℝ n β₁ := contDiff_infty.1 hβ₁ n
        have hρ : ContDiff ℝ n (fun p : ℝ × ℝ => p.1 + p.1 ^ 3 * α p) :=
          contDiff_fst.add ((contDiff_fst.pow 3).mul hαn)
        have hGc : ContDiffAt ℝ n G (x, φ x) := by
          have hφρ : ContDiffAt ℝ n (fun p : ℝ × ℝ => φ (p.1 + p.1 ^ 3 * α p)) (x, φ x) :=
            h1.comp (x, φ x) hρ.contDiffAt
          exact ((hφρ.mul (contDiffAt_const.add ((contDiff_fst.pow 2).mul hαn).contDiffAt)).sub
            contDiffAt_snd).sub ((contDiff_fst.pow 2).mul hβn).contDiffAt
        have hφx : ContinuousAt φ x :=
          (hφc.mono Ioo_subset_Ico_self).continuousAt (isOpen_Ioo.mem_nhds (hI x hx).1)
        have := contDiffAt_of_implicit (Φ := G) (ψ := φ) (m := (n : ℕ∞))
          (by exact_mod_cast hn) (by exact_mod_cast hGc) (hGd x hx) hφx
          (by
            filter_upwards [isOpen_Ioo.mem_nhds (hI x hx).1] with r hr
            rw [hGz r hr, hGz x (hI x hx).1])
        exact_mod_cast this
    intro x hx
    obtain ⟨j, hj⟩ := exists_iterate_lt hRc hRI hx hηn
    exact P j x hx hj
  -- `C^∞` on `[0, r₀)`
  refine ⟨r₀, hr₀0, hr₀r₁, ?_⟩
  rw [contDiffOn_infty]
  intro n
  obtain ⟨ηn, hηn, hCn⟩ := hk n
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h | h
  · subst h
    have h1 : ContDiffWithinAt ℝ n φ (Ico 0 ηn) 0 := hCn 0 ⟨le_rfl, hηn⟩
    rw [← Ici_inter_Iio] at h1
    have h2 := (contDiffWithinAt_inter (Iio_mem_nhds hηn)).1 h1
    exact h2.mono Ico_subset_Ici_self
  · exact ((hpt (n + 1) (by omega) x ⟨h, hx.2⟩).of_le
      (by exact_mod_cast Nat.le_succ n)).contDiffWithinAt

/-- **The `1:4` fast curve is `C^∞` on one interval.** In the setting of `resonance14_fast_curve`
with `F` of class `C^∞` (no smoothness of `U`, no rectification of the fast set): for every fast
direction `ζ` the fast curve `φ` (with `φ 0 = 0`) is `C^∞` on some `[0, r₀)`. -/
@[tmio T, powerlib_foundation] theorem resonance14_fast_curve_smooth_interval
    {F : ℝ² → ℝ²} {U : ℝ² → ℂ} {μ c d c₂ e₁ e₀ : ℂ} (hμ : ‖μ‖ = 1) (h4 : μ ^ 4 = 1)
    (hUx : (fun x => U x - Map.cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2)
    (hD : (fun x => U (F x) - nf14 μ c d c₂ e₁ e₀ (U x)) =O[𝓝 0] fun x => ‖x‖ ^ 6)
    (hFx : F =O[𝓝 0] fun x => ‖x‖)
    (hl : (conj μ * c).re < 0) (hdc : ‖d‖ = ‖c‖) (hΛ : 0 < r14BoundaryCoeff c d c₂ e₁ e₀)
    (hFc : Continuous F) (hUc : Continuous U)
    (hDL : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
      ‖(U (F x') - nf14 μ c d c₂ e₁ e₀ (U x')) - (U (F x) - nf14 μ c d c₂ e₁ e₀ (U x))‖ ≤
        K * max ‖x‖ ‖x'‖ ^ 5 * ‖U x' - U x‖)
    (hUL : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ x x' : ℝ², ‖x‖ < ρ → ‖x'‖ < ρ →
      ‖(U x' - Map.cplx x') - (U x - Map.cplx x)‖ ≤ K * max ‖x‖ ‖x'‖ * ‖x' - x‖)
    (hF : ContDiff ℝ ∞ F) :
    ∃ r₁ > 0, ∀ ζ : ℂ, μ ^ 2 * conj c / d * ζ ^ 4 = 1 → ∃ φ : ℝ → ℝ, φ 0 = 0 ∧
      (∀ r ∈ Ioo 0 r₁, φ r ∈ Icc (-1 : ℝ) 1 ∧
        ∀ τ ∈ Icc (-1 : ℝ) 1,
          ((∀ lam > 0, ∀ᶠ j : ℕ in Filter.atTop, quartic (μ ^ 2 * conj c / d)
              (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I))))) ≤
            lam * quartic (-c / d)
              (U (F^[j] (Map.ofCplx ((r : ℂ) * ζ * (1 + (τ : ℂ) * Complex.I)))))) ↔
            τ = φ r)) ∧
      ∃ r₀, 0 < r₀ ∧ r₀ ≤ r₁ ∧ ContDiffOn ℝ ∞ φ (Ico 0 r₀) := by
  have hF' : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 3) F := by
    have e : (((⊤ : ℕ∞) : WithTop ℕ∞) + 3) = ∞ := by norm_cast
    rw [e]; exact hF
  obtain ⟨r₁, hr₁, hall⟩ := resonance14_fast_curve_invariant hμ h4 hUx hD hFx hl hdc hΛ hFc hUc
    hDL hUL hF'
  refine ⟨r₁, hr₁, fun ζ hζ => ?_⟩
  obtain ⟨φ, α, β₁, hα, hβ, hα0, hβ0, hβd, -, hφ0, hφc, hchar, r₂, hr₂, hr₂r, hinv⟩ :=
    hall ζ hζ
  have hφc₂ : ContinuousOn φ (Ico 0 r₂) := hφc.mono (Ico_subset_Ico_right hr₂r)
  obtain ⟨hk, -⟩ := parabolic_invariant_graph_smooth_chart hα hβ (by rw [hα0]; linarith) hβ0
    (by rw [hα0, hβd]; linarith) hr₂ hφc₂ hφ0
    (fun r hr => ⟨(hinv r hr).2.2.1, (hinv r hr).2.2.2⟩)
  obtain ⟨r₀, hr₀, hr₀r, hsm⟩ := contDiffOn_infty_of_germs hα hβ hr₂ hφc₂ hφ0
    (fun r hr => ⟨(hinv r hr).1, (hinv r hr).2.1, (hinv r hr).2.2.2⟩)
    (fun k => by obtain ⟨η, hη, -, hd⟩ := hk k; exact ⟨η, hη, hd⟩)
  exact ⟨φ, hφ0, hchar, r₀, hr₀, hr₀r.trans hr₂r, hsm⟩

end powerlib.Map.StrongResonanceFastCurveGeneralSmoothInterval
