import theorem.Map.NeimarkSackerRate

/-! # A pair of critical multipliers `e^{±iθ}`: the escape time and the uniqueness of `ρ_M > 0`

`theorem/Map/NeimarkSackerRate.lean` reads the first **negative** radial coefficient `ρ_M` of a
planar map with multipliers `μ, μ̄` (`|μ| = 1`) off the decay rate of one orbit, which makes it
(and its index `M`) independent of the normal form; its Scope leaves the positive case open (no
forward rate exists, the orbits leave). This module closes it with the **escape time**: in the
normal-form coordinate `V = |U(cplx x)|²` (`NeimarkSackerRate.nfSq`) the inverse power
`V^{−M}` now **decreases** by `M ρ_M` per step, so the number `T` of steps an orbit starting at
`x` spends in the punctured ball `0 < ‖y‖ < r` satisfies
`V(x)^{−M} − (4/r²)^M ≤ (1 + ε) M ρ_M T` and `(1 − ε) M ρ_M (T − 1) ≤ V(x)^{−M}`, hence
`T ‖x‖^{2M} → 1/(M ρ_M)` as `x → 0` for every fixed small `r`. The escape time is defined by the
map alone, so two normal forms give the same index and the same coefficient.

* **The exit time of a decreasing quantity** (`exit_time`): if `|P(F x) − P(x) + c| ≤ ε c` on
  `S`, `P ≥ 0` on `S`, `P(F x) ≤ B` when `x ∈ S`, `F x ∉ S`, then every orbit starting in `S`
  leaves `S`, and its exit time `T` obeys `P(x) − B ≤ (1 + ε) c T`, `(1 − ε) c (T − 1) ≤ P(x)`.
* **The step law for `ρ_M ≠ 0`** (`tendsto_nfSq_inv_pow_of_ne`):
  `V(F x)^{−M} − V(x)^{−M} → −M ρ_M` as `x → 0`, `x ≠ 0` (the base proves the case `ρ_M < 0`).
* **The escape bounds** (`escape_bounds`) for `ρ_M > 0`, for every ball radius `r ≤ r₀(ε)`.
* **Uniqueness** (`radialCoeff_unique_of_pos`): two normal forms of the same map with positive
  first nonvanishing radial coefficients have the same index and the same coefficient; with
  `radialCoeff_unique_of_neg` and the verdicts of `neimarkSacker_of_normalForm` (a negative one
  makes `0` asymptotically stable, a positive one unstable): the first **nonvanishing** radial
  coefficient and its index do not depend on the normal form (**`radialCoeff_unique`**).

Scope.
* Planar maps `F : ℝ² → ℝ²` in the complex coordinate `Map.cplx` with a near-identity polynomial
  change `U` conjugating `F` to `nfPoly a K` up to `O(‖x‖^{N+1})`, `2M + 1 ≤ N`: the hypotheses
  of `Map.NeimarkSackerHigher.neimarkSacker_of_normalForm`. No inverse map is used (the backward
  rate would need the local inverse of `F`, not formalized): the escape time replaces it.
* Not covered: a normal form whose radial coefficients vanish up to the order it resolves, next
  to one with a nonvanishing coefficient of higher index than the first one resolves (the
  orders are then not comparable). The escape time of a map on `ℝⁿ` and of the Poincaré map of
  a periodic orbit is carried over through the restricted map in
  `theorem/Periodic/NeimarkSackerRateReduction.lean`
  (`NeimarkSackerRateReduction.ns_escape_of_candidate`, `ns_escape_of_jet`).
* Generic; nothing here describes a physical system (foundation).

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §4.7 (the Neimark–Sacker
normal form and its radial map); Iooss, *Bifurcation of Maps and Applications* (1979); the open
item of `theorem/Map/NeimarkSackerRate.lean` (Scope: "The uniqueness of a positive first radial
coefficient is not shown").

Results.
* The exit time: **`exit_time`**.
* The positive case: `tendsto_nfSq_inv_pow_of_ne`, **`escape_bounds`**.
* Uniqueness: **`radialCoeff_unique_of_pos`**, **`radialCoeff_unique`**.

Corrections.
None: closes an open item.

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

open Filter Topology Asymptotics ComplexConjugate MvPolynomial

namespace powerlib.Map.NeimarkSackerEscape

open Map.NeimarkSackerHigher Map.NeimarkSackerRate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ## The exit time of a decreasing quantity -/

/-- **The exit time.** If `P` drops by `c(1 ± ε)` per step on `S` (`0 < c`, `ε < 1`), is
nonnegative on `S`, and is at most `B` at the first point outside `S`, then every orbit starting
in `S` leaves `S`, and every exit time `T` (the orbit is in `S` before `T`, not at `T`) obeys
`P(x) − B ≤ (1 + ε) c T` and `(1 − ε) c (T − 1) ≤ P(x)`. -/
@[tmio T, powerlib_foundation] theorem exit_time {X : Type*} {F : X → X} {P : X → ℝ}
    {S : Set X} {c ε B : ℝ} (hc : 0 < c) (hε1 : ε < 1)
    (hstep : ∀ x ∈ S, |P (F x) - P x + c| ≤ ε * c) (hP : ∀ x ∈ S, 0 ≤ P x)
    (hB : ∀ x ∈ S, F x ∉ S → P (F x) ≤ B) {x : X} (hx : x ∈ S) :
    (∃ T : ℕ, (∀ j < T, F^[j] x ∈ S) ∧ F^[T] x ∉ S) ∧
      ∀ T : ℕ, (∀ j < T, F^[j] x ∈ S) → F^[T] x ∉ S →
        P x - B ≤ (1 + ε) * c * T ∧ (1 - ε) * c * (T - 1) ≤ P x := by
  have hiter : ∀ k : ℕ, (∀ j < k, F^[j] x ∈ S) →
      P x - (1 + ε) * c * k ≤ P (F^[k] x) ∧ P (F^[k] x) ≤ P x - (1 - ε) * c * k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih fun j hj => h j (by omega)
      have hk := abs_le.mp (hstep _ (h k (by omega)))
      rw [Function.iterate_succ_apply']
      push_cast
      constructor <;> nlinarith [hk.1, hk.2]
  refine ⟨?_, fun T hT hTS => ?_⟩
  · by_contra hne
    push Not at hne
    have hall : ∀ k, F^[k] x ∈ S := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih => exact hne k ih
    have hpos : 0 < (1 - ε) * c := by nlinarith
    obtain ⟨k, hk⟩ := exists_nat_gt (P x / ((1 - ε) * c))
    have h1 := (hiter k fun j _ => hall j).2
    have h2 := hP _ (hall k)
    rw [div_lt_iff₀ hpos] at hk
    nlinarith
  · have hT0 : T ≠ 0 := by rintro rfl; exact hTS hx
    obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT0
    have h1 := hiter T' fun j hj => hT j (by omega)
    have h2 := hiter (T' + 1) hT
    have hS' := hT T' (by omega)
    have hb := hB _ hS' (by rwa [← Function.iterate_succ_apply' F T' x])
    have hp := hP _ hS'
    rw [← Function.iterate_succ_apply' F T' x] at hb
    push_cast at h2 ⊢
    constructor <;> nlinarith [h1.2, h2.1]

/-! ## The positive case -/

section Escape

variable {F : ℝ² → ℝ²} {μ : ℂ} {U : MvPolynomial (Fin 2) ℂ} {a : ℕ → ℂ} {K N M : ℕ}

/-- **The inverse power moves by `−M ρ_M` per step** for every `ρ_M ≠ 0`:
`V(F x)^{−M} − V(x)^{−M} → −M ρ_M` as `x → 0`, `x ≠ 0` (`V = nfSq U`); the base proves the
case `ρ_M < 0` (`NeimarkSackerRate.tendsto_nfSq_inv_pow`). -/
@[tmio T, powerlib_foundation] theorem tendsto_nfSq_inv_pow_of_ne (hμ : ‖μ‖ = 1)
    (hU : OrdGE 2 (U - X 0)) (ha0 : a 0 = μ)
    (hconj : (fun x : ℝ² => ev U (Map.cplx (F x)) - ev (nfPoly a K) (ev U (Map.cplx x)))
      =O[𝓝 0] fun x => ‖x‖ ^ (N + 1))
    (hM : 1 ≤ M) (hMN : 2 * M + 1 ≤ N) (hρ : ∀ m, 1 ≤ m → m < M → radialCoeff a K m = 0)
    (hne : radialCoeff a K M ≠ 0) :
    Tendsto (fun x => (nfSq U (F x) ^ M)⁻¹ - (nfSq U x ^ M)⁻¹) (𝓝[≠] 0)
      (𝓝 (M * -radialCoeff a K M)) := by
  have hstep := nfSq_step hμ hU ha0 hconj hM hMN hρ hne
  set ρ := radialCoeff a K M with hρdef
  set V : ℝ² → ℝ := nfSq U with hVdef
  have hVpos : ∀ᶠ x in 𝓝[≠] (0 : ℝ²), 0 < V x := by
    filter_upwards [nhdsWithin_le_nhds (nfSq_bounds hU), self_mem_nhdsWithin] with x hx hx0
    have : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    nlinarith [hx.1]
  have hV0 : Tendsto V (𝓝[≠] 0) (𝓝 0) := by
    have h1 := (nfSq_sub hU).trans_tendsto (by
      simpa using (tendsto_norm_zero (E := ℝ²)).pow 3 : Tendsto (fun x : ℝ² => ‖x‖ ^ 3)
        (𝓝 0) (𝓝 0))
    have h2 := h1.add ((tendsto_norm_zero (E := ℝ²)).pow 2)
    simp only [sub_add_cancel, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  set s : ℝ² → ℝ := fun x => (V (F x) - V x) / V x with hs
  have hsV : Tendsto (fun x => s x / V x ^ M) (𝓝[≠] 0) (𝓝 ρ) := by
    have h1 := (hstep.mono (nhdsWithin_le_nhds (s := {0}ᶜ))).tendsto_div_nhds_zero
    have h2 := h1.add (tendsto_const_nhds (x := ρ))
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [hVpos] with x hx
    simp only [hs]
    field_simp
    ring
  have hs0 : Tendsto s (𝓝[≠] 0) (𝓝 0) := by
    have := hsV.mul (hV0.pow M)
    rw [zero_pow (by omega), mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hVpos] with x hx
    field_simp
  have hd : HasDerivAt (fun t : ℝ => ((1 + t) ^ M)⁻¹) (-(M : ℝ)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (1 + t) ^ M) ((M : ℝ) * (1 + 0) ^ (M - 1) * 1) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_add 1).fun_pow M
    have h2 := h1.fun_inv (by norm_num)
    convert h2 using 1
    simp
  have hEs := hd.isLittleO.comp_tendsto hs0
  have hsO : s =O[𝓝[≠] 0] fun x => V x ^ M := by
    have h1 : (fun x => s x / V x ^ M) =O[𝓝[≠] 0] fun _ => (1 : ℝ) := hsV.isBigO_one ℝ
    refine (h1.mul (isBigO_refl (fun x => V x ^ M) _)).congr' ?_ ?_
    · filter_upwards [hVpos] with x hx
      field_simp
    · exact Eventually.of_forall fun x => one_mul _
  have hEV := (hEs.trans_isBigO (hsO.congr_left fun x => by simp)).tendsto_div_nhds_zero
  have hlim := (hsV.const_mul (-(M : ℝ))).add hEV
  simp only [add_zero] at hlim
  rw [show (M : ℝ) * -ρ = -(M : ℝ) * ρ by ring]
  refine hlim.congr' ?_
  filter_upwards [hVpos] with x hx
  have hFx : V (F x) = V x * (1 + s x) := by simp only [hs]; field_simp; ring
  simp only [Function.comp_apply, smul_eq_mul, hFx, mul_pow, mul_inv]
  field_simp
  ring

/-- **The escape bounds at a positive first radial coefficient.** Under the hypotheses of
`Map.NeimarkSackerHigher.neimarkSacker_of_normalForm` with `ρ_M > 0`, for every `0 < ε < 1`
there is `r₀ > 0` such that for every radius `0 < r ≤ r₀` and every `0 < ‖x‖ < r` the orbit of
`x` leaves the punctured ball `0 < ‖y‖ < r`, and each exit time `T` satisfies
`V(x)^{−M} − (4/r²)^M ≤ (1 + ε) M ρ_M T` and `(1 − ε) M ρ_M (T − 1) ≤ V(x)^{−M}`
(`V = nfSq U`). -/
@[tmio T, powerlib_foundation] theorem escape_bounds (hμ : ‖μ‖ = 1) (hU : OrdGE 2 (U - X 0))
    (ha0 : a 0 = μ) (hstep : F =O[𝓝 0] fun x => ‖x‖)
    (hconj : (fun x : ℝ² => ev U (Map.cplx (F x)) - ev (nfPoly a K) (ev U (Map.cplx x)))
      =O[𝓝 0] fun x => ‖x‖ ^ (N + 1))
    (hM : 1 ≤ M) (hMN : 2 * M + 1 ≤ N) (hρ : ∀ m, 1 ≤ m → m < M → radialCoeff a K m = 0)
    (hpos : 0 < radialCoeff a K M) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ x : ℝ², x ≠ 0 → ‖x‖ < r →
      (∃ T : ℕ, (∀ j < T, F^[j] x ≠ 0 ∧ ‖F^[j] x‖ < r) ∧ ¬ (F^[T] x ≠ 0 ∧ ‖F^[T] x‖ < r)) ∧
      ∀ T : ℕ, (∀ j < T, F^[j] x ≠ 0 ∧ ‖F^[j] x‖ < r) → ¬ (F^[T] x ≠ 0 ∧ ‖F^[T] x‖ < r) →
        (nfSq U x ^ M)⁻¹ - (4 / r ^ 2) ^ M ≤ (1 + ε) * (M * radialCoeff a K M) * T ∧
        (1 - ε) * (M * radialCoeff a K M) * (T - 1) ≤ (nfSq U x ^ M)⁻¹ := by
  set ρ := radialCoeff a K M with hρdef
  set c : ℝ := M * ρ with hcdef
  have hc : 0 < c := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  -- the step law on a punctured ball
  have ht := tendsto_nfSq_inv_pow_of_ne hμ hU ha0 hconj hM hMN hρ hpos.ne'
  have h1 := ht.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε * c))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨r₁, hr₁, hr₁b⟩ := h1
  -- `‖F x‖ ≤ C ‖x‖`
  obtain ⟨C, hC, hCb⟩ := hstep.exists_pos
  obtain ⟨r₂, hr₂, hr₂b⟩ := Metric.eventually_nhds_iff.mp hCb.bound
  -- the comparison `‖y‖²/4 ≤ V y ≤ 4 ‖y‖²`
  obtain ⟨r₃, hr₃, hr₃b⟩ := Metric.eventually_nhds_iff.mp (nfSq_bounds hU)
  refine ⟨min r₁ (min r₂ (r₃ / C)), by positivity, fun r hr hrr x hx0 hxr => ?_⟩
  have hr1 : r ≤ r₁ := hrr.trans (min_le_left _ _)
  have hr2 : r ≤ r₂ := hrr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr3 : r ≤ r₃ / C := hrr.trans ((min_le_right _ _).trans (min_le_right _ _))
  set S : Set ℝ² := {y | y ≠ 0 ∧ ‖y‖ < r} with hS
  set P : ℝ² → ℝ := fun y => (nfSq U y ^ M)⁻¹ with hP
  have hVnn : ∀ y, 0 ≤ nfSq U y := fun y => by simp only [nfSq]; positivity
  have hstepS : ∀ y ∈ S, |P (F y) - P y + c| ≤ ε * c := by
    rintro y ⟨hy0, hyr⟩
    have := hr₁b (by rw [dist_zero_right]; linarith) hy0
    rw [Real.dist_eq] at this
    simp only [hP]
    rw [show (nfSq U (F y) ^ M)⁻¹ - (nfSq U y ^ M)⁻¹ + c =
      (nfSq U (F y) ^ M)⁻¹ - (nfSq U y ^ M)⁻¹ - M * -ρ by rw [hcdef]; ring]
    exact this.le
  have hPS : ∀ y ∈ S, 0 ≤ P y := fun y _ => inv_nonneg.mpr (pow_nonneg (hVnn y) M)
  have hBS : ∀ y ∈ S, F y ∉ S → P (F y) ≤ (4 / r ^ 2) ^ M := by
    rintro y ⟨hy0, hyr⟩ hFy
    have hFb : ‖F y‖ ≤ C * ‖y‖ := by
      have := hr₂b (by rw [dist_zero_right]; linarith)
      rwa [norm_norm] at this
    have hFr3 : ‖F y‖ < r₃ := by
      have : C * ‖y‖ < C * (r₃ / C) := mul_lt_mul_of_pos_left (by linarith) hC
      rw [mul_div_cancel₀ _ hC.ne'] at this
      linarith
    have hb := hr₃b (by rw [dist_zero_right]; exact hFr3)
    simp only [hS, Set.mem_ofPred_eq, not_and_or, not_not, not_lt] at hFy
    simp only [hP]
    rcases hFy with h0 | hge
    · have : nfSq U (F y) = 0 := by
        have hn : ‖F y‖ = 0 := by rw [h0, norm_zero]
        have h2 := hb.2
        rw [hn] at h2
        exact le_antisymm (by linarith) (hVnn _)
      rw [this, zero_pow (by omega), inv_zero]
      positivity
    · have hlow : r ^ 2 / 4 ≤ nfSq U (F y) := by
        have : r ^ 2 ≤ ‖F y‖ ^ 2 := pow_le_pow_left₀ hr.le hge 2
        linarith [hb.1]
      have hp : 0 < (r ^ 2 / 4) ^ M := by positivity
      rw [show (4 / r ^ 2) ^ M = ((r ^ 2 / 4) ^ M)⁻¹ by rw [← inv_pow, inv_div]]
      exact inv_anti₀ hp (pow_le_pow_left₀ (by positivity) hlow M)
  have hxS : x ∈ S := ⟨hx0, hxr⟩
  exact exit_time hc hε1 hstepS hPS hBS hxS

/-- `‖y‖²/V(y) → 1` as `y → 0`, `y ≠ 0`. -/
@[tmio T, powerlib_foundation] private theorem tendsto_sq_div_nfSq (hU : OrdGE 2 (U - X 0)) :
    Tendsto (fun y : ℝ² => ‖y‖ ^ 2 / nfSq U y) (𝓝[≠] 0) (𝓝 1) := by
  have h1 := ((nfSq_sub hU).trans_isLittleO (isLittleO_norm_pow_norm_pow (E' := ℝ²)
    (by norm_num : 2 < 3))).mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h2 := h1.tendsto_div_nhds_zero
  have h3 : Tendsto (fun y : ℝ² => nfSq U y / ‖y‖ ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    have := h2.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have : 0 < ‖y‖ := norm_pos_iff.mpr hy
    field_simp
    ring
  have := h3.inv₀ one_ne_zero
  rw [inv_one] at this
  refine this.congr' ?_
  filter_upwards with y
  rw [inv_div]

/-- Two normal forms with positive first coefficients: eliminating the common exit time,
`(1 − ε) c' (V(x)^{−M} − B) ≤ (1 + ε) c (V'(x)^{−M'} + (1 − ε) c')` near `0`,
`c = M ρ_M`, `c' = M' ρ'_{M'}`. -/
@[tmio T, powerlib_foundation] private theorem cross (hμ : ‖μ‖ = 1)
    (hstep : F =O[𝓝 0] fun x => ‖x‖)
    (hU : OrdGE 2 (U - X 0)) (ha0 : a 0 = μ)
    (hconj : (fun x : ℝ² => ev U (Map.cplx (F x)) - ev (nfPoly a K) (ev U (Map.cplx x)))
      =O[𝓝 0] fun x => ‖x‖ ^ (N + 1))
    (hM : 1 ≤ M) (hMN : 2 * M + 1 ≤ N) (hρ : ∀ m, 1 ≤ m → m < M → radialCoeff a K m = 0)
    (hpos : 0 < radialCoeff a K M)
    {U' : MvPolynomial (Fin 2) ℂ} {a' : ℕ → ℂ} {K' N' M' : ℕ} (hU' : OrdGE 2 (U' - X 0))
    (ha0' : a' 0 = μ)
    (hconj' : (fun x : ℝ² => ev U' (Map.cplx (F x)) - ev (nfPoly a' K') (ev U' (Map.cplx x)))
      =O[𝓝 0] fun x => ‖x‖ ^ (N' + 1))
    (hM' : 1 ≤ M') (hMN' : 2 * M' + 1 ≤ N') (hρ' : ∀ m, 1 ≤ m → m < M' → radialCoeff a' K' m = 0)
    (hpos' : 0 < radialCoeff a' K' M') {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ B : ℝ, ∀ᶠ x in 𝓝[≠] (0 : ℝ²),
      (1 - ε) * (M' * radialCoeff a' K' M') * ((nfSq U x ^ M)⁻¹ - B) ≤
        (1 + ε) * (M * radialCoeff a K M) *
          ((nfSq U' x ^ M')⁻¹ + (1 - ε) * (M' * radialCoeff a' K' M')) := by
  obtain ⟨r₀, hr₀, h1⟩ := escape_bounds hμ hU ha0 hstep hconj hM hMN hρ hpos hε hε1
  obtain ⟨r₀', hr₀', h2⟩ := escape_bounds hμ hU' ha0' hstep hconj' hM' hMN' hρ' hpos' hε hε1
  set r := min r₀ r₀' with hr
  have hr0 : 0 < r := lt_min hr₀ hr₀'
  refine ⟨(4 / r ^ 2) ^ M, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr0)]
    with x hx0 hxr
  rw [Metric.mem_ball, dist_zero_right] at hxr
  obtain ⟨⟨T, hT, hTS⟩, hb⟩ := h1 r hr0 (min_le_left _ _) x hx0 hxr
  obtain ⟨-, hb'⟩ := h2 r hr0 (min_le_right _ _) x hx0 hxr
  obtain ⟨e1, -⟩ := hb T hT hTS
  obtain ⟨-, e2⟩ := hb' T hT hTS
  set c := (M : ℝ) * radialCoeff a K M
  set c' := (M' : ℝ) * radialCoeff a' K' M'
  have hc : 0 < c := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  have hc' : 0 < c' := by
    have : (0 : ℝ) < M' := by exact_mod_cast hM'
    positivity
  have hq : 0 < 1 - ε := by linarith
  have hq' : 0 < 1 + ε := by linarith
  -- `(1 − ε) c' X ≤ (1 − ε) c' (1 + ε) c T ≤ (1 + ε) c (V'^{−M'} + (1 − ε) c')`
  have k1 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ (1 - ε) * c')
  have k2 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ (1 + ε) * c)
  nlinarith [k1, k2]

/-- **The first positive radial coefficient is unique.** If `U, a, K` and `U', a', K'` are two
normal forms of the same planar map `F` (each with the hypotheses of `escape_bounds`) whose
first nonvanishing radial coefficients `ρ_M(a)`, `ρ_{M'}(a')` are positive, then `M = M'` and
`ρ_M(a) = ρ_M(a')`: both are read off the escape time `T(x) ‖x‖^{2M} → 1/(M ρ_M)`. -/
@[tmio T, powerlib_foundation] theorem radialCoeff_unique_of_pos (hμ : ‖μ‖ = 1)
    (hstep : F =O[𝓝 0] fun x => ‖x‖)
    (hU : OrdGE 2 (U - X 0)) (ha0 : a 0 = μ)
    (hconj : (fun x : ℝ² => ev U (Map.cplx (F x)) - ev (nfPoly a K) (ev U (Map.cplx x)))
      =O[𝓝 0] fun x => ‖x‖ ^ (N + 1))
    (hM : 1 ≤ M) (hMN : 2 * M + 1 ≤ N) (hρ : ∀ m, 1 ≤ m → m < M → radialCoeff a K m = 0)
    (hpos : 0 < radialCoeff a K M)
    {U' : MvPolynomial (Fin 2) ℂ} {a' : ℕ → ℂ} {K' N' M' : ℕ} (hU' : OrdGE 2 (U' - X 0))
    (ha0' : a' 0 = μ)
    (hconj' : (fun x : ℝ² => ev U' (Map.cplx (F x)) - ev (nfPoly a' K') (ev U' (Map.cplx x)))
      =O[𝓝 0] fun x => ‖x‖ ^ (N' + 1))
    (hM' : 1 ≤ M') (hMN' : 2 * M' + 1 ≤ N') (hρ' : ∀ m, 1 ≤ m → m < M' → radialCoeff a' K' m = 0)
    (hpos' : 0 < radialCoeff a' K' M') :
    M = M' ∧ radialCoeff a K M = radialCoeff a' K' M' := by
  -- `L(x) = V(x)^{−M} ‖x‖^{2M} → 1`
  have hL : ∀ {U : MvPolynomial (Fin 2) ℂ} {M : ℕ}, OrdGE 2 (U - X 0) →
      Tendsto (fun x : ℝ² => (nfSq U x ^ M)⁻¹ * (‖x‖ ^ 2) ^ M) (𝓝[≠] 0) (𝓝 1) := by
    intro U M hU
    have := (tendsto_sq_div_nfSq hU).pow M
    rw [one_pow] at this
    refine this.congr fun x => ?_
    rw [div_pow, div_eq_inv_mul]
  have hf : Tendsto (fun x : ℝ² => ‖x‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have := ((tendsto_norm_zero (E := ℝ²)).pow 2).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using this
  have hfp : ∀ n : ℕ, 1 ≤ n → Tendsto (fun x : ℝ² => (‖x‖ ^ 2) ^ n) (𝓝[≠] 0) (𝓝 0) :=
    fun n hn => by have := hf.pow n; rwa [zero_pow (by omega)] at this
  have hc : 0 < (M : ℝ) * radialCoeff a K M := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  have hc' : 0 < (M' : ℝ) * radialCoeff a' K' M' := by
    have : (0 : ℝ) < M' := by exact_mod_cast hM'
    positivity
  -- the index: `M < M'` is impossible (and symmetrically)
  have hlt : ∀ {U U' : MvPolynomial (Fin 2) ℂ} {M M' : ℕ} {c c' B' : ℝ}, 0 < c → 0 < c' →
      OrdGE 2 (U - X 0) → OrdGE 2 (U' - X 0) → M < M' → 1 ≤ M →
      (∀ᶠ x in 𝓝[≠] (0 : ℝ²), (1 - 1 / 2) * c * ((nfSq U' x ^ M')⁻¹ - B') ≤
        (1 + 1 / 2) * c' * ((nfSq U x ^ M)⁻¹ + (1 - 1 / 2) * c)) → False := by
    intro U U' M M' c c' B' hc hc' hU hU' hMM hM1 hev
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hMM
    have hlim1 : Tendsto (fun x : ℝ² => (1 - 1 / 2) * c * ((nfSq U' x ^ (M + d + 1))⁻¹ *
        (‖x‖ ^ 2) ^ (M + d + 1) - B' * (‖x‖ ^ 2) ^ (M + d + 1))) (𝓝[≠] 0)
        (𝓝 ((1 - 1 / 2) * c * (1 - B' * 0))) :=
      ((hL hU').sub ((hfp _ (by omega)).const_mul B')).const_mul _
    have hlim2 : Tendsto (fun x : ℝ² => (1 + 1 / 2) * c' * ((nfSq U x ^ M)⁻¹ *
        (‖x‖ ^ 2) ^ M * (‖x‖ ^ 2) ^ (d + 1) + (1 - 1 / 2) * c * (‖x‖ ^ 2) ^ (M + d + 1)))
        (𝓝[≠] 0) (𝓝 ((1 + 1 / 2) * c' * (1 * 0 + (1 - 1 / 2) * c * 0))) :=
      (((hL hU).mul (hfp _ (by omega))).add ((hfp _ (by omega)).const_mul _)).const_mul _
    have hle := le_of_tendsto_of_tendsto hlim1 hlim2 (by
      filter_upwards [hev] with x hx
      have h0 : 0 ≤ (‖x‖ ^ 2) ^ (M + d + 1) := by positivity
      have := mul_le_mul_of_nonneg_right hx h0
      have e : (‖x‖ ^ 2) ^ (M + d + 1) = (‖x‖ ^ 2) ^ M * (‖x‖ ^ 2) ^ (d + 1) := by
        rw [← pow_add]; ring_nf
      rw [e] at this ⊢
      nlinarith [this])
    norm_num at hle
    linarith
  obtain ⟨B₁, hB₁⟩ := cross hμ hstep hU ha0 hconj hM hMN hρ hpos hU' ha0' hconj' hM' hMN' hρ'
    hpos' (ε := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨B₂, hB₂⟩ := cross hμ hstep hU' ha0' hconj' hM' hMN' hρ' hpos' hU ha0 hconj hM hMN hρ
    hpos (ε := 1 / 2) (by norm_num) (by norm_num)
  have hMM : M = M' := by
    rcases lt_trichotomy M M' with h | h | h
    · exact (hlt hc hc' hU hU' h hM hB₂).elim
    · exact h
    · exact (hlt hc' hc hU' hU h hM' hB₁).elim
  subst hMM
  refine ⟨rfl, ?_⟩
  -- the coefficient: `(1 − ε) ρ ≤ (1 + ε) ρ'` for every `ε`, and symmetrically
  have hcoef : ∀ {U U' : MvPolynomial (Fin 2) ℂ} {ρ ρ' : ℝ}, 0 < ρ → 0 < ρ' →
      OrdGE 2 (U - X 0) → OrdGE 2 (U' - X 0) →
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ B : ℝ, ∀ᶠ x in 𝓝[≠] (0 : ℝ²),
        (1 - ε) * (M * ρ') * ((nfSq U x ^ M)⁻¹ - B) ≤
          (1 + ε) * (M * ρ) * ((nfSq U' x ^ M)⁻¹ + (1 - ε) * (M * ρ'))) → ρ' ≤ ρ := by
    intro U U' ρ ρ' hρ0 hρ0' hU hU' hev
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have key : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) * ρ' ≤ (1 + ε) * ρ := by
      intro ε hε hε1
      obtain ⟨B, hB⟩ := hev ε hε hε1
      have hlim1 : Tendsto (fun x : ℝ² => (1 - ε) * (M * ρ') * ((nfSq U x ^ M)⁻¹ *
          (‖x‖ ^ 2) ^ M - B * (‖x‖ ^ 2) ^ M)) (𝓝[≠] 0)
          (𝓝 ((1 - ε) * (M * ρ') * (1 - B * 0))) :=
        ((hL hU).sub ((hfp _ hM).const_mul B)).const_mul _
      have hlim2 : Tendsto (fun x : ℝ² => (1 + ε) * (M * ρ) * ((nfSq U' x ^ M)⁻¹ *
          (‖x‖ ^ 2) ^ M + (1 - ε) * (M * ρ') * (‖x‖ ^ 2) ^ M)) (𝓝[≠] 0)
          (𝓝 ((1 + ε) * (M * ρ) * (1 + (1 - ε) * (M * ρ') * 0))) :=
        ((hL hU').add ((hfp _ hM).const_mul _)).const_mul _
      have hle := le_of_tendsto_of_tendsto hlim1 hlim2 (by
        filter_upwards [hB] with x hx
        have h0 : 0 ≤ (‖x‖ ^ 2) ^ M := by positivity
        have := mul_le_mul_of_nonneg_right hx h0
        nlinarith [this])
      simp only [mul_zero, sub_zero, add_zero, mul_one] at hle
      have : (M : ℝ) * ((1 - ε) * ρ') ≤ M * ((1 + ε) * ρ) := by linarith
      exact le_of_mul_le_mul_left this hM0
    have hlim : Tendsto (fun ε : ℝ => (1 + ε) * ρ - (1 - ε) * ρ') (𝓝[>] 0)
        (𝓝 ((1 + 0) * ρ - (1 - 0) * ρ')) :=
      (((tendsto_const_nhds.add tendsto_id).mul tendsto_const_nhds).sub
        ((tendsto_const_nhds.sub tendsto_id).mul tendsto_const_nhds)).mono_left
          nhdsWithin_le_nhds
    have : (0 : ℝ) ≤ (1 + 0) * ρ - (1 - 0) * ρ' := ge_of_tendsto hlim (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
      linarith [key ε hε.1 hε.2])
    linarith
  have e1 := hcoef hpos' hpos hU' hU fun ε hε hε1 =>
    cross hμ hstep hU' ha0' hconj' hM' hMN' hρ' hpos' hU ha0 hconj hM hMN hρ hpos hε hε1
  have e2 := hcoef hpos hpos' hU hU' fun ε hε hε1 =>
    cross hμ hstep hU ha0 hconj hM hMN hρ hpos hU' ha0' hconj' hM' hMN' hρ' hpos' hε hε1
  linarith

/-- **The first nonvanishing radial coefficient is an invariant of the map.** If `U, a, K` and
`U', a', K'` are two normal forms of the same planar map `F` (with the hypotheses of
`Map.NeimarkSackerHigher.neimarkSacker_of_normalForm`, `2M + 1 ≤ N`, `2M' + 1 ≤ N'`) whose first
nonvanishing radial coefficients are `ρ_M(a) ≠ 0` and `ρ_{M'}(a') ≠ 0`, then `M = M'` and
`ρ_M(a) = ρ_M(a')`: equal signs by the verdicts (asymptotic stability against instability),
then the rate (`radialCoeff_unique_of_neg`) or the escape time (`radialCoeff_unique_of_pos`). -/
@[tmio T, powerlib_foundation] theorem radialCoeff_unique (hμ : ‖μ‖ = 1)
    (hstep : F =O[𝓝 0] fun x => ‖x‖)
    (hU : OrdGE 2 (U - X 0)) (ha0 : a 0 = μ)
    (hconj : (fun x : ℝ² => ev U (Map.cplx (F x)) - ev (nfPoly a K) (ev U (Map.cplx x)))
      =O[𝓝 0] fun x => ‖x‖ ^ (N + 1))
    (hM : 1 ≤ M) (hMN : 2 * M + 1 ≤ N) (hρ : ∀ m, 1 ≤ m → m < M → radialCoeff a K m = 0)
    (hne : radialCoeff a K M ≠ 0)
    {U' : MvPolynomial (Fin 2) ℂ} {a' : ℕ → ℂ} {K' N' M' : ℕ} (hU' : OrdGE 2 (U' - X 0))
    (ha0' : a' 0 = μ)
    (hconj' : (fun x : ℝ² => ev U' (Map.cplx (F x)) - ev (nfPoly a' K') (ev U' (Map.cplx x)))
      =O[𝓝 0] fun x => ‖x‖ ^ (N' + 1))
    (hM' : 1 ≤ M') (hMN' : 2 * M' + 1 ≤ N') (hρ' : ∀ m, 1 ≤ m → m < M' → radialCoeff a' K' m = 0)
    (hne' : radialCoeff a' K' M' ≠ 0) :
    M = M' ∧ radialCoeff a K M = radialCoeff a' K' M' := by
  have v := neimarkSacker_of_normalForm hμ hU ha0 hstep hconj hM hMN hρ
  have v' := neimarkSacker_of_normalForm hμ hU' ha0' hstep hconj' hM' hMN' hρ'
  rcases hne.lt_or_gt with h | h <;> rcases hne'.lt_or_gt with h' | h'
  · exact radialCoeff_unique_of_neg hμ hstep hU ha0 hconj hM hMN hρ h hU' ha0' hconj' hM' hMN'
      hρ' h'
  · exact ((v'.2 h') (v.1 h).1).elim
  · exact ((v.2 h) (v'.1 h').1).elim
  · exact radialCoeff_unique_of_pos hμ hstep hU ha0 hconj hM hMN hρ h hU' ha0' hconj' hM' hMN'
      hρ' h'

end Escape

end powerlib.Map.NeimarkSackerEscape
