import theorem.Map.NeimarkSackerHigher

/-! # A pair of critical multipliers `e^{±iθ}`: the algebraic rate of decay

`theorem/Map/NeimarkSackerHigher.lean` decides a fixed point of a planar map with multipliers
`μ, μ̄` (`|μ| = 1`) by the first nonvanishing radial coefficient `ρ_M` of its normal form; when
`ρ_M < 0` the decay is not geometric (the derivative is a rotation) but algebraic. This module
proves the rate. With `V(x) = |U(cplx x)|²` in the normal-form coordinate (`nfSq`):

* **The radial law** (`nfSq_step`): `V(F x) = V(x) + ρ_M V(x)^{M+1} + o(V(x)^{M+1})`, and
  `V(x) = ‖x‖² + O(‖x‖³)` (`nfSq_sub`, `nfSq_bounds`).
* **The inverse power advances by `M |ρ_M|`** (`tendsto_nfSq_inv_pow`):
  `V(F x)^{−M} − V(x)^{−M} → M |ρ_M|` as `x → 0`, `x ≠ 0` (for every `ρ_M ≠ 0`: `→ −M ρ_M`).
* **Two-sided bounds** (`ns_rate`): for every `0 < ε < 1` and every orbit starting at
  `0 < ‖x‖ < δ(ε)`, `V(x)^{−M} + (1 − ε) M |ρ_M| k ≤ V(Fᵏ x)^{−M} ≤ V(x)^{−M} + (1 + ε) M |ρ_M| k`
  (by induction, `inv_pow_iterate`); in particular `|w_k|^{2M} ≤ 1/((1 − ε) M |ρ_M| k)`
  uniformly.
* **The asymptotic rate** (`ns_rate_tendsto`): `k ‖Fᵏ x‖^{2M} → 1/(M |ρ_M|)` for every such orbit
  (restarting the bounds along the orbit, `tendsto_div_of_linear_bounds`, and
  `V(y)/‖y‖² → 1`); for `M = 1`, `ρ₁ = 2 ℓ₁`, `ℓ₁ = Re(μ̄ c₁)`: `k |z_k|² → 1/(2 |ℓ₁|)`
  (`ns_rate_first`). From the expansion `Pf` of the map: `ns_rate_of_expansion`
  (`conj_of_expansion`).
* **Corollaries.** `0` is not locally exponentially stable
  (`not_locallyExponentiallyStable_of_rate`); the first negative radial coefficient and its
  index do not depend on the normal form
  (`radialCoeff_unique_of_neg`: both are read off the rate of one orbit).
* **The uniform lower bound `c₋/k ≤ |w_k|²` is false** (`not_uniform_lower_rate`): it fails at
  `k = 1` for small initial data, since `F(x) → 0`; the correct lower bound is the one of
  `ns_rate`, `V(Fᵏ x)^{−M} ≤ V(x)^{−M} + (1 + ε) M |ρ_M| k`.

Scope.
* Planar maps `F : ℝ² → ℝ²` in the complex coordinate `Map.cplx`, with a near-identity polynomial
  change `U` conjugating `F` to a normal form `nfPoly a K` up to `O(‖x‖^{N+1})` (the hypotheses of
  `Map.NeimarkSackerHigher.neimarkSacker_of_normalForm`), or with the expansion `Pf` of `F` and
  the normal form of `Map.NeimarkSackerHigher.exists_normalForm`; the map semantics of
  `theorem/Map/Defs.lean`.
* Only a first **negative** radial coefficient is treated (the unstable case `ρ_M > 0` has no
  forward rate; the backward rate needs the inverse map, not formalized). A positive first
  radial coefficient is unique as well, read off the escape time
  (`theorem/Map/NeimarkSackerEscape.lean`, `NeimarkSackerEscape.radialCoeff_unique`). The rate
  for maps on `ℝⁿ` and for the Poincaré map of a periodic orbit is carried over through the
  restricted map in `theorem/Periodic/NeimarkSackerRateReduction.lean`
  (`NeimarkSackerRateReduction.ns_rate_of_candidate`, `NeimarkSackerRateReduction.ns_rate_of_jet`).
* Generic; nothing here describes a physical system (foundation).

Source: Kuznetsov, *Elements of Applied Bifurcation Theory* (3rd ed.), §4.7 (the Neimark–Sacker
normal form, the radial map `ρ ↦ ρ(1 + d ρ² + …)`); Iooss, *Bifurcation of Maps and
Applications* (1979); the former open items of `theorem/Map/NeimarkSacker.lean` (the algebraic
rate `|w|² ~ 1/(2|ℓ₁| k)` and the exclusion of exponential stability, now closed here).

Results.
* The radial law: `nfSq`, `nfSq_sub`, `nfSq_bounds`, `nfSq_step`, `tendsto_nfSq_inv_pow`.
* The rate: `inv_pow_iterate`, **`ns_rate`**, `tendsto_div_of_linear_bounds`,
  **`ns_rate_tendsto`**, `conj_of_expansion`, **`ns_rate_of_expansion`**, **`ns_rate_first`**.
* Corollaries: **`not_locallyExponentiallyStable_of_rate`**, **`radialCoeff_unique_of_neg`**.
* The false uniform lower bound: **`not_uniform_lower_rate`**.

Corrections.
The brief's two-sided bound `c₋/k ≤ |w_k|² ≤ c₊/k` "for small initial data" holds only on the upper
side uniformly; the lower side fails for every `c₋ > 0` (`not_uniform_lower_rate`) and is replaced
by `1/|w_k|^{2M} ≤ 1/|w_0|^{2M} + (1 + ε) M |ρ_M| k` and the limit `k |w_k|^{2M} → 1/(M |ρ_M|)`.

Family and connection conclusions.
None: static evidence on maps.
-/

noncomputable section

open Filter Topology Asymptotics ComplexConjugate MvPolynomial

namespace powerlib.Map.NeimarkSackerRate

open Map.NeimarkSackerHigher

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ## The radial estimate of a normal form -/

section Estimate

variable {F : ℝ² → ℝ²} {μ : ℂ} {U : MvPolynomial (Fin 2) ℂ} {a : ℕ → ℂ} {K N M : ℕ}

/-- The squared modulus `V(x) = |U(cplx x)|²` in the normal-form coordinate. -/
def nfSq (U : MvPolynomial (Fin 2) ℂ) (x : ℝ²) : ℝ := ‖ev U (Map.cplx x)‖ ^ 2

/-- **The squared modulus is `‖x‖²` to second order**: `|U(z)| = |z| + O(|z|²)` for a
near-identity `U`, so `V(x) − ‖x‖² = O(‖x‖³)`. -/
@[tmio T, powerlib_foundation] theorem nfSq_sub (hU : OrdGE 2 (U - X 0)) :
    (fun x => nfSq U x - ‖x‖ ^ 2) =O[𝓝 0] fun x => ‖x‖ ^ 3 := by
  have hc : (fun x : ℝ² => Map.cplx x) =O[𝓝 0] fun x => ‖x‖ :=
    IsBigO.of_bound 1 (Eventually.of_forall fun x => by rw [Map.norm_cplx, norm_norm, one_mul])
  have hc0 : Tendsto (fun x : ℝ² => Map.cplx x) (𝓝 0) (𝓝 0) :=
    hc.trans_tendsto (tendsto_norm_zero (E := ℝ²))
  have hU1 : OrdGE 1 U := by
    have := (ordGE_X 0).add (hU.mono one_le_two)
    rwa [add_sub_cancel] at this
  have hu2 : (fun x => ev U (Map.cplx x) - Map.cplx x) =O[𝓝 0] fun x => ‖x‖ ^ 2 :=
    (isBigO_ev hU hc hc0).congr_left fun x => by simp
  have huO : (fun x => ev U (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ :=
    (isBigO_ev hU1 hc hc0).congr_right fun x => pow_one _
  -- `|u|² − |z|² = (|u| − |z|)(|u| + |z|)`
  have hb : ∀ x : ℝ², ‖nfSq U x - ‖x‖ ^ 2‖ ≤
      ‖ev U (Map.cplx x) - Map.cplx x‖ * (‖ev U (Map.cplx x)‖ + ‖x‖) := fun x => by
    have h1 : |‖ev U (Map.cplx x)‖ - ‖Map.cplx x‖| ≤ ‖ev U (Map.cplx x) - Map.cplx x‖ :=
      abs_norm_sub_norm_le _ _
    rw [Map.norm_cplx] at h1
    rw [Real.norm_eq_abs, nfSq, show ‖ev U (Map.cplx x)‖ ^ 2 - ‖x‖ ^ 2 =
      (‖ev U (Map.cplx x)‖ - ‖x‖) * (‖ev U (Map.cplx x)‖ + ‖x‖) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖ev U (Map.cplx x)‖ + ‖x‖)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)).trans
    (hu2.norm_left.mul (huO.norm_left.add (isBigO_refl (fun x : ℝ² => ‖x‖) _))) |>.congr_right
      fun x => by ring
  rw [one_mul]
  exact (hb x).trans (Real.le_norm_self _)

/-- Near `0`, `‖x‖²/4 ≤ V(x) ≤ 4 ‖x‖²`. -/
@[tmio T, powerlib_foundation] theorem nfSq_bounds (hU : OrdGE 2 (U - X 0)) :
    ∀ᶠ x in 𝓝 (0 : ℝ²), (1 / 4) * ‖x‖ ^ 2 ≤ nfSq U x ∧ nfSq U x ≤ 4 * ‖x‖ ^ 2 := by
  have h := ((nfSq_sub hU).trans_isLittleO (isLittleO_norm_pow_norm_pow (E' := ℝ²)
    (by norm_num : 2 < 3))).bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs, norm_pow, norm_norm] at hx
  have := abs_le.mp hx
  constructor <;> nlinarith [this.1, this.2, sq_nonneg ‖x‖]

/-- **The radial law of a normal form.** Under the hypotheses of
`Map.NeimarkSackerHigher.neimarkSacker_of_normalForm` (a near-identity `U` conjugating `F` to
`G = nfPoly a K` up to `O(‖x‖^{N+1})`, `a₀ = μ`, `|μ| = 1`, `ρ₁ = … = ρ_{M−1} = 0`,
`2M + 1 ≤ N`) and `ρ_M ≠ 0`: `V(F x) = V(x) + ρ_M V(x)^{M+1} + o(V(x)^{M+1})`, `V = nfSq U`. -/
@[tmio T, powerlib_foundation] theorem nfSq_step (hμ : ‖μ‖ = 1) (hU : OrdGE 2 (U - X 0))
    (ha0 : a 0 = μ)
    (hconj : (fun x : ℝ² => ev U (Map.cplx (F x)) - ev (nfPoly a K) (ev U (Map.cplx x)))
      =O[𝓝 0] fun x => ‖x‖ ^ (N + 1))
    (hM : 1 ≤ M) (hMN : 2 * M + 1 ≤ N) (hρ : ∀ m, 1 ≤ m → m < M → radialCoeff a K m = 0)
    (hne : radialCoeff a K M ≠ 0) :
    (fun x => nfSq U (F x) - nfSq U x - radialCoeff a K M * nfSq U x ^ (M + 1)) =o[𝓝 0]
      fun x => nfSq U x ^ (M + 1) := by
  set ρ := radialCoeff a K M with hρdef
  set u : ℝ² → ℂ := fun x => ev U (Map.cplx x) with hudef
  set V : ℝ² → ℝ := nfSq U with hVdef
  have hVu : ∀ x, V x = ‖u x‖ ^ 2 := fun x => rfl
  have hc : (fun x : ℝ² => Map.cplx x) =O[𝓝 0] fun x => ‖x‖ :=
    IsBigO.of_bound 1 (Eventually.of_forall fun x => by rw [Map.norm_cplx, norm_norm, one_mul])
  have hc0 : Tendsto (fun x : ℝ² => Map.cplx x) (𝓝 0) (𝓝 0) :=
    hc.trans_tendsto (tendsto_norm_zero (E := ℝ²))
  have hU1 : OrdGE 1 U := by
    have := (ordGE_X 0).add (hU.mono one_le_two)
    rwa [add_sub_cancel] at this
  have huO : u =O[𝓝 0] fun x => ‖x‖ := (isBigO_ev hU1 hc hc0).congr_right fun x => pow_one _
  have hu0 : Tendsto u (𝓝 0) (𝓝 0) := tendsto_ev hU1 hc0
  have hVnn : ∀ x, 0 ≤ V x := fun x => by rw [hVu]; positivity
  have hV0 : Tendsto V (𝓝 0) (𝓝 0) := by
    have := hu0.norm.pow 2
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact this
  have hVO : V =O[𝓝 0] fun x => ‖x‖ ^ 2 :=
    (huO.norm_left.pow 2).congr_left fun x => by simp [hVu]
  have hMK : M < 2 * K + 1 := by
    by_contra h
    apply hne
    rw [hρdef, radialCoeff, Polynomial.coeff_eq_zero_of_natDegree_lt, Complex.zero_re]
    exact lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (add_le_add
      (natDegree_radPoly _ _) (natDegree_radPoly _ _))) (by omega)
  have hrad := (isBigO_norm_sq_nfRadial (by rw [ha0, hμ]) hM hMK hρ).comp_tendsto hV0
  -- `‖G(u)‖² − V − ρ V^{M+1} = O(‖x‖^{2M+4})`
  have hG : (fun x => ‖ev (nfPoly a K) (u x)‖ ^ 2 - V x - ρ * V x ^ (M + 1)) =O[𝓝 0]
      fun x => ‖x‖ ^ (2 * M + 4) := by
    have e : ∀ x, ‖ev (nfPoly a K) (u x)‖ ^ 2 - V x - ρ * V x ^ (M + 1) =
        V x * (‖nfRadial a K (V x)‖ ^ 2 - 1 - ρ * V x ^ M) := fun x => by
      rw [ev_nfPoly, norm_mul, mul_pow, hVu]; ring
    simp_rw [e]
    refine (hVO.mul (hrad.trans ((hVO.pow (M + 1))))).congr_right fun x => ?_
    ring
  -- `V(F x) − ‖G(u)‖² = O(‖x‖^{N+2})`
  have hGu : (fun x => ev (nfPoly a K) (u x)) =O[𝓝 0] fun x => ‖x‖ :=
    (isBigO_ev (ordGE_one_nfPoly a K) huO hu0).congr_right fun x => pow_one _
  have hFG : (fun x => V (F x) - ‖ev (nfPoly a K) (u x)‖ ^ 2) =O[𝓝 0]
      fun x => ‖x‖ ^ (N + 1) * ‖x‖ := by
    have hb : ∀ x, ‖V (F x) - ‖ev (nfPoly a K) (u x)‖ ^ 2‖ ≤
        ‖u (F x) - ev (nfPoly a K) (u x)‖ *
          (2 * ‖ev (nfPoly a K) (u x)‖ + ‖u (F x) - ev (nfPoly a K) (u x)‖) := fun x => by
      set g := ev (nfPoly a K) (u x)
      set w := u (F x)
      have h1 : |‖w‖ - ‖g‖| ≤ ‖w - g‖ := abs_norm_sub_norm_le w g
      have h2 : ‖w‖ + ‖g‖ ≤ 2 * ‖g‖ + ‖w - g‖ := by
        have := norm_le_insert' w g; linarith
      rw [Real.norm_eq_abs, show V (F x) - ‖g‖ ^ 2 = (‖w‖ - ‖g‖) * (‖w‖ + ‖g‖) by
        rw [hVu]; ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖w‖ + ‖g‖)]
      exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
    have hEO : (fun x : ℝ² => ‖u (F x) - ev (nfPoly a K) (u x)‖) =O[𝓝 0] fun x => ‖x‖ :=
      hconj.norm_left.trans ((Dynamics.isBigO_pow_of_tendsto tendsto_norm_zero
        (by omega : 1 ≤ N + 1)).congr_right fun x => pow_one _)
    refine (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)).trans
      (hconj.norm_left.mul ((hGu.norm_left.const_mul_left 2).add hEO))
    rw [one_mul]
    exact (hb x).trans (Real.le_norm_self _)
  have hD : (fun x => V (F x) - V x - ρ * V x ^ (M + 1)) =O[𝓝 0]
      fun x => ‖x‖ ^ (2 * M + 3) := by
    have h1 : (fun x : ℝ² => ‖x‖ ^ (N + 1) * ‖x‖) =O[𝓝 0]
        fun x => ‖x‖ ^ (2 * M + 3) :=
      (Dynamics.isBigO_pow_of_tendsto tendsto_norm_zero
        (by omega : 2 * M + 3 ≤ N + 1 + 1)).congr_left fun x => by ring
    have h2 : (fun x : ℝ² => ‖x‖ ^ (2 * M + 4)) =O[𝓝 0] fun x => ‖x‖ ^ (2 * M + 3) :=
      Dynamics.isBigO_pow_of_tendsto tendsto_norm_zero (by omega)
    exact ((hFG.trans h1).add (hG.trans h2)).congr_left fun x => by ring
  have hlow : (fun x : ℝ² => ‖x‖ ^ (2 * M + 2)) =O[𝓝 0] fun x => V x ^ (M + 1) := by
    refine IsBigO.of_bound (4 ^ (M + 1)) ?_
    filter_upwards [nfSq_bounds hU] with x hx
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (pow_nonneg (hVnn x) _),
      show 2 * M + 2 = 2 * (M + 1) by ring, pow_mul]
    have : ‖x‖ ^ 2 ≤ 4 * V x := by linarith [hx.1]
    calc (‖x‖ ^ 2) ^ (M + 1) ≤ (4 * V x) ^ (M + 1) :=
          pow_le_pow_left₀ (by positivity) this _
      _ = 4 ^ (M + 1) * V x ^ (M + 1) := by rw [mul_pow]
  exact (hD.trans_isLittleO (isLittleO_norm_pow_norm_pow (E' := ℝ²) (by omega))).trans_isBigO
    hlow

/-- **The inverse power moves by `−M ρ_M` per step.** Under the hypotheses of `nfSq_step`
(`ρ_M ≠ 0`): `V(F x)^{−M} − V(x)^{−M} → −M ρ_M` as `x → 0`, `x ≠ 0` (`= M |ρ_M|` for `ρ_M < 0`)
(`V(F x) = V(1 + s)`, `s = ρ_M V^M + o(V^M)`, and `(1 + s)^{−M} = 1 − M s + o(s)`). -/
@[tmio T, powerlib_foundation] theorem tendsto_nfSq_inv_pow (hμ : ‖μ‖ = 1)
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
  -- `V > 0` on a punctured neighbourhood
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
  -- `s = V(F x)/V(x) − 1`, `s / V^M → ρ`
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
  -- `(1 + s)^{−M} = 1 − M s + o(s)`
  have hd : HasDerivAt (fun t : ℝ => ((1 + t) ^ M)⁻¹) (-(M : ℝ)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (1 + t) ^ M) ((M : ℝ) * (1 + 0) ^ (M - 1) * 1) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_add 1).fun_pow M
    have h2 := h1.fun_inv (by norm_num)
    convert h2 using 1
    simp
  have hE := hd.isLittleO
  have hEs := hE.comp_tendsto hs0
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

end Estimate

/-! ## The algebraic rate -/

section Rate

/-- **The inverse power along an orbit.** If `F` maps `S` into itself and
`|V(F x)^{−M} − V(x)^{−M} − c| ≤ ε c` on `S`, then along every orbit starting in `S`:
`V(x)^{−M} + (1 − ε) c k ≤ V(Fᵏ x)^{−M} ≤ V(x)^{−M} + (1 + ε) c k`. -/
@[tmio T, powerlib_foundation] theorem inv_pow_iterate {X : Type*} {F : X → X} {V : X → ℝ}
    {S : Set X} {M : ℕ} {c ε : ℝ} (hS : ∀ x ∈ S, F x ∈ S)
    (hstep : ∀ x ∈ S, |(V (F x) ^ M)⁻¹ - (V x ^ M)⁻¹ - c| ≤ ε * c) {x : X} (hx : x ∈ S)
    (k : ℕ) :
    F^[k] x ∈ S ∧ (V x ^ M)⁻¹ + (1 - ε) * c * k ≤ (V (F^[k] x) ^ M)⁻¹ ∧
      (V (F^[k] x) ^ M)⁻¹ ≤ (V x ^ M)⁻¹ + (1 + ε) * c * k := by
  induction k with
  | zero => simp [hx]
  | succ k ih =>
    obtain ⟨hk, h1, h2⟩ := ih
    have h := abs_le.mp (hstep _ hk)
    rw [Function.iterate_succ_apply']
    refine ⟨hS _ hk, ?_, ?_⟩ <;> push_cast <;> nlinarith [h.1, h.2]

variable {F : ℝ² → ℝ²} {μ : ℂ} {U : MvPolynomial (Fin 2) ℂ} {a : ℕ → ℂ} {K N M : ℕ}

/-- **The algebraic rate at a first negative radial coefficient.** Under the hypotheses of
`Map.NeimarkSackerHigher.neimarkSacker_of_normalForm` with `ρ_M < 0` (`ρ₁ = … = ρ_{M−1} = 0`,
`2M + 1 ≤ N`), for every `0 < ε < 1` there is `δ > 0` such that every orbit starting at
`0 < ‖x‖ < δ` stays off `0`, with `‖Fᵏ x‖²/4 ≤ V(Fᵏ x) ≤ 4 ‖Fᵏ x‖²` (`V = nfSq U`) and
`V(x)^{−M} + (1 − ε) M |ρ_M| k ≤ V(Fᵏ x)^{−M} ≤ V(x)^{−M} + (1 + ε) M |ρ_M| k`: the
`M`-th power of `|w_k|²` decays like `1/(M |ρ_M| k)`. -/
@[tmio T, powerlib_foundation] theorem ns_rate (hμ : ‖μ‖ = 1) (hU : OrdGE 2 (U - X 0))
    (ha0 : a 0 = μ) (hstep : F =O[𝓝 0] fun x => ‖x‖)
    (hconj : (fun x : ℝ² => ev U (Map.cplx (F x)) - ev (nfPoly a K) (ev U (Map.cplx x)))
      =O[𝓝 0] fun x => ‖x‖ ^ (N + 1))
    (hM : 1 ≤ M) (hMN : 2 * M + 1 ≤ N) (hρ : ∀ m, 1 ≤ m → m < M → radialCoeff a K m = 0)
    (hneg : radialCoeff a K M < 0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ δ > 0, ∀ x : ℝ², x ≠ 0 → ‖x‖ < δ → ∀ k : ℕ, F^[k] x ≠ 0 ∧
      (1 / 4) * ‖F^[k] x‖ ^ 2 ≤ nfSq U (F^[k] x) ∧ nfSq U (F^[k] x) ≤ 4 * ‖F^[k] x‖ ^ 2 ∧
      (nfSq U x ^ M)⁻¹ + (1 - ε) * (M * -radialCoeff a K M) * k ≤ (nfSq U (F^[k] x) ^ M)⁻¹ ∧
      (nfSq U (F^[k] x) ^ M)⁻¹ ≤ (nfSq U x ^ M)⁻¹ + (1 + ε) * (M * -radialCoeff a K M) * k := by
  set c : ℝ := M * -radialCoeff a K M with hc
  have hc0 : 0 < c := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    rw [hc]; nlinarith
  set V : ℝ² → ℝ := nfSq U with hVdef
  have hT := tendsto_nfSq_inv_pow hμ hU ha0 hconj hM hMN hρ hneg.ne
  have hev1 : ∀ᶠ x in 𝓝[≠] (0 : ℝ²), |(V (F x) ^ M)⁻¹ - (V x ^ M)⁻¹ - c| ≤ ε * c := by
    filter_upwards [hT.eventually (Metric.closedBall_mem_nhds c (by positivity : 0 < ε * c))]
      with x hx
    rwa [Real.dist_eq] at hx
  obtain ⟨L, hL⟩ := hstep.bound
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ²), ((1 / 4) * ‖x‖ ^ 2 ≤ V x ∧ V x ≤ 4 * ‖x‖ ^ 2) ∧
      ‖F x‖ ≤ L * ‖x‖ ∧ (x ≠ 0 → |(V (F x) ^ M)⁻¹ - (V x ^ M)⁻¹ - c| ≤ ε * c) := by
    filter_upwards [nfSq_bounds hU, hL, eventually_nhdsWithin_iff.mp hev1] with x h1 h2 h3
    exact ⟨h1, by rwa [norm_norm] at h2, h3⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hb : ∀ y : ℝ², ‖y‖ < r₀ → _ := fun y hy => hball (by rwa [dist_zero_right])
  set r₁ := r₀ / (|L| + 1) with hr₁
  have hr₁0 : 0 < r₁ := by positivity
  have hr₁r₀ : r₁ ≤ r₀ := div_le_self hr₀.le (by linarith [abs_nonneg L])
  set δ := r₁ / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  set S : Set ℝ² := {y | y ≠ 0 ∧ ‖y‖ < r₁ ∧ V y ≤ 4 * δ ^ 2} with hSdef
  have hV0 : V 0 = 0 := by
    have := (hb 0 (by simpa using hr₀)).1.2
    have h0 := (hb 0 (by simpa using hr₀)).1.1
    simp only [norm_zero] at this h0
    linarith
  have hSpos : ∀ y ∈ S, 0 < V y := fun y hy => by
    have h1 := (hb y (lt_of_lt_of_le hy.2.1 hr₁r₀)).1.1
    have : 0 < ‖y‖ := norm_pos_iff.mpr hy.1
    nlinarith
  have hSstep : ∀ y ∈ S, |(V (F y) ^ M)⁻¹ - (V y ^ M)⁻¹ - c| ≤ ε * c := fun y hy =>
    (hb y (lt_of_lt_of_le hy.2.1 hr₁r₀)).2.2 hy.1
  have hSinv : ∀ y ∈ S, F y ∈ S := by
    intro y hy
    have hy0 := hSpos y hy
    have hyr : ‖y‖ < r₀ := lt_of_lt_of_le hy.2.1 hr₁r₀
    have hd := abs_le.mp (hSstep y hy)
    have hFpos : 0 < V (F y) := by
      rcases (show 0 ≤ V (F y) from by simp only [hVdef, nfSq]; positivity).lt_or_eq with h | h
      · exact h
      · exfalso
        rw [← h, zero_pow (by omega), inv_zero] at hd
        have : 0 < (V y ^ M)⁻¹ := by positivity
        nlinarith [hd.1]
    have hlt : V (F y) < V y := by
      have h1 : (V y ^ M)⁻¹ < (V (F y) ^ M)⁻¹ := by nlinarith [hd.1]
      rw [inv_lt_inv₀ (by positivity) (by positivity)] at h1
      exact lt_of_pow_lt_pow_left₀ M hy0.le h1
    have hFr : ‖F y‖ < r₀ := by
      have h1 := (hb y hyr).2.1
      calc ‖F y‖ ≤ L * ‖y‖ := h1
        _ ≤ |L| * ‖y‖ := by gcongr; exact le_abs_self L
        _ ≤ |L| * r₁ := by gcongr; exact hy.2.1.le
        _ < (|L| + 1) * r₁ := by nlinarith
        _ = r₀ := by rw [hr₁]; field_simp
    have hFlow := (hb (F y) hFr).1.1
    refine ⟨fun h => by rw [h, hV0] at hFpos; exact lt_irrefl 0 hFpos, ?_, by linarith [hy.2.2]⟩
    have hsq : ‖F y‖ ^ 2 < (4 * δ) ^ 2 := by nlinarith [hy.2.2]
    calc ‖F y‖ < 4 * δ := by
          have h4 : 0 ≤ ‖F y‖ := norm_nonneg _
          nlinarith [hsq]
      _ = r₁ := by rw [hδ]; ring
  refine ⟨δ, hδ0, fun x hx0 hxδ k => ?_⟩
  have hxS : x ∈ S := by
    refine ⟨hx0, by linarith, ?_⟩
    have := (hb x (by linarith)).1.2
    nlinarith [norm_nonneg x]
  obtain ⟨hk, h1, h2⟩ := inv_pow_iterate hSinv hSstep hxS k
  have hkr : ‖F^[k] x‖ < r₀ := lt_of_lt_of_le hk.2.1 hr₁r₀
  exact ⟨hk.1, (hb _ hkr).1.1, (hb _ hkr).1.2, h1, h2⟩

/-- **Two-sided linear bounds with constants `1 ± ε` give the slope.** If for every
`0 < ε < 1` some tail of `A` satisfies `A(k₀) + (1 − ε) c j ≤ A(k₀ + j) ≤ A(k₀) + (1 + ε) c j`,
then `A(k)/k → c`. -/
@[tmio T, powerlib_foundation] theorem tendsto_div_of_linear_bounds {A : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ k₀ : ℕ, ∀ j : ℕ, A k₀ + (1 - ε) * c * j ≤ A (k₀ + j) ∧
      A (k₀ + j) ≤ A k₀ + (1 + ε) * c * j) :
    Tendsto (fun k : ℕ => A k / k) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  set ε := min (1 / 2) (η / (2 * c)) with hεdef
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hεc : ε * c ≤ η / 2 := by
    have := min_le_right (1 / 2 : ℝ) (η / (2 * c))
    calc ε * c ≤ η / (2 * c) * c := by gcongr
      _ = η / 2 := by field_simp
  obtain ⟨k₀, hk₀⟩ := h ε hε0 hε1
  set B := |A k₀ - c * k₀| with hB
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (2 * B / η)
  refine ⟨k₀ + K₁ + 1, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = k₀ + j := ⟨k - k₀, by omega⟩
  have hj := hk₀ j
  have hkpos : (0 : ℝ) < ((k₀ + j : ℕ) : ℝ) := by exact_mod_cast (show 0 < k₀ + j by omega)
  have hkK : (K₁ : ℝ) < ((k₀ + j : ℕ) : ℝ) := by exact_mod_cast (show K₁ < k₀ + j by omega)
  rw [Real.dist_eq, abs_lt]
  have hdiff : |A (k₀ + j) - c * ((k₀ + j : ℕ) : ℝ)| ≤ B + ε * c * j := by
    rw [abs_le]; push_cast
    constructor
    · have := (abs_le.mp (le_refl B)).1
      rw [hB] at this ⊢
      have h' := neg_abs_le (A k₀ - c * k₀)
      nlinarith [hj.1]
    · have h' := le_abs_self (A k₀ - c * k₀)
      rw [hB]
      nlinarith [hj.2]
  have hjk : (j : ℝ) ≤ ((k₀ + j : ℕ) : ℝ) := by exact_mod_cast (show j ≤ k₀ + j by omega)
  have hBk : B / ((k₀ + j : ℕ) : ℝ) < η / 2 := by
    rw [div_lt_iff₀ hkpos]
    have : 2 * B / η < ((k₀ + j : ℕ) : ℝ) := lt_trans hK₁ hkK
    rw [div_lt_iff₀ hη] at this
    linarith
  have hbound : |A (k₀ + j) / ((k₀ + j : ℕ) : ℝ) - c| < η := by
    have e : A (k₀ + j) / ((k₀ + j : ℕ) : ℝ) - c =
        (A (k₀ + j) - c * ((k₀ + j : ℕ) : ℝ)) / ((k₀ + j : ℕ) : ℝ) := by
      field_simp
    rw [e, abs_div, abs_of_pos hkpos, div_lt_iff₀ hkpos]
    calc |A (k₀ + j) - c * ((k₀ + j : ℕ) : ℝ)| ≤ B + ε * c * j := hdiff
      _ ≤ B + η / 2 * ((k₀ + j : ℕ) : ℝ) := by
          have : ε * c * j ≤ η / 2 * j := by
            exact mul_le_mul_of_nonneg_right hεc (Nat.cast_nonneg j)
          nlinarith
      _ < η * ((k₀ + j : ℕ) : ℝ) := by
          rw [div_lt_iff₀ hkpos] at hBk; nlinarith
  exact abs_lt.mp hbound

/-- **The asymptotic rate.** Under the hypotheses of `ns_rate` (without `ε`): every orbit
starting at `0 < ‖x‖ < δ` tends to `0` with `k ‖Fᵏ x‖^{2M} → 1/(M |ρ_M|)`; for `M = 1`,
`ρ₁ = 2 ℓ₁`, this is `k ‖Fᵏ x‖² → 1/(2 |ℓ₁|)` (`ns_rate_first`). -/
@[tmio T, powerlib_foundation] theorem ns_rate_tendsto (hμ : ‖μ‖ = 1) (hU : OrdGE 2 (U - X 0))
    (ha0 : a 0 = μ) (hstep : F =O[𝓝 0] fun x => ‖x‖)
    (hconj : (fun x : ℝ² => ev U (Map.cplx (F x)) - ev (nfPoly a K) (ev U (Map.cplx x)))
      =O[𝓝 0] fun x => ‖x‖ ^ (N + 1))
    (hM : 1 ≤ M) (hMN : 2 * M + 1 ≤ N) (hρ : ∀ m, 1 ≤ m → m < M → radialCoeff a K m = 0)
    (hneg : radialCoeff a K M < 0) :
    ∃ δ > 0, ∀ x : ℝ², x ≠ 0 → ‖x‖ < δ → Tendsto (fun k => F^[k] x) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ => (k : ℝ) * ‖F^[k] x‖ ^ (2 * M)) atTop
        (𝓝 (1 / (M * -radialCoeff a K M))) := by
  set c : ℝ := M * -radialCoeff a K M with hc
  have hc0 : 0 < c := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    rw [hc]; nlinarith
  have hR := fun ε (hε : 0 < ε) (hε1 : ε < 1) =>
    ns_rate hμ hU ha0 hstep hconj hM hMN hρ hneg hε hε1
  obtain ⟨δ, hδ, hR0⟩ := hR (1 / 2) (by norm_num) (by norm_num)
  refine ⟨δ, hδ, fun x hx0 hxδ => ?_⟩
  set V : ℝ² → ℝ := nfSq U with hVdef
  set A : ℕ → ℝ := fun k => (V (F^[k] x) ^ M)⁻¹ with hA
  have hVk : ∀ k, 0 < V (F^[k] x) := fun k => by
    obtain ⟨hk0, hlow, -⟩ := hR0 x hx0 hxδ k
    have : 0 < ‖F^[k] x‖ := norm_pos_iff.mpr hk0
    nlinarith
  -- the orbit tends to `0`
  have hy0 : Tendsto (fun k => F^[k] x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hup : ∀ k : ℕ, 1 ≤ k → ‖F^[k] x‖ ^ (2 * M) ≤ 4 ^ M * (2 / (c * k)) := by
      intro k hk
      obtain ⟨-, hlow, -, h1, -⟩ := hR0 x hx0 hxδ k
      have hA0 : 0 ≤ (V x ^ M)⁻¹ :=
        inv_nonneg.mpr (pow_nonneg (by simp only [hVdef, nfSq]; positivity) M)
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
      have h2 : c * k / 2 ≤ (V (F^[k] x) ^ M)⁻¹ := by nlinarith
      have hVM : V (F^[k] x) ^ M ≤ 2 / (c * k) := by
        have hp : 0 < V (F^[k] x) ^ M := pow_pos (hVk k) M
        rw [le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left h2 hp.le
        rw [mul_inv_cancel₀ hp.ne'] at this
        nlinarith
      calc ‖F^[k] x‖ ^ (2 * M) = (‖F^[k] x‖ ^ 2) ^ M := by rw [pow_mul]
        _ ≤ (4 * V (F^[k] x)) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
        _ = 4 ^ M * V (F^[k] x) ^ M := mul_pow _ _ _
        _ ≤ 4 ^ M * (2 / (c * k)) := by gcongr
    have hlim : Tendsto (fun k : ℕ => (4 : ℝ) ^ M * (2 / (c * k))) atTop (𝓝 0) := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc0
      have h2 := (this.inv_tendsto_atTop).const_mul ((4 : ℝ) ^ M * 2)
      rw [mul_zero] at h2
      refine h2.congr fun k => ?_
      simp only [Pi.inv_apply]
      field_simp
    have hp : Tendsto (fun k => ‖F^[k] x‖ ^ (2 * M)) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun k => by positivity)
        (eventually_atTop.mpr ⟨1, hup⟩) hlim
    rw [Metric.tendsto_atTop] at hp ⊢
    intro r hr
    obtain ⟨K₀, hK₀⟩ := hp (r ^ (2 * M)) (by positivity)
    refine ⟨K₀, fun k hk => ?_⟩
    have h1 := hK₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact lt_of_pow_lt_pow_left₀ (2 * M) hr.le h1
  -- `A k / k → c`
  have hAk : Tendsto (fun k : ℕ => A k / k) atTop (𝓝 c) := by
    refine tendsto_div_of_linear_bounds hc0 fun ε hε hε1 => ?_
    obtain ⟨δ', hδ', hR'⟩ := hR ε hε hε1
    obtain ⟨k₀, hk₀⟩ := (hy0.eventually (Metric.ball_mem_nhds 0 hδ')).exists
    rw [dist_zero_right] at hk₀
    refine ⟨k₀, fun j => ?_⟩
    have hne := (hR0 x hx0 hxδ k₀).1
    obtain ⟨-, -, -, h1, h2⟩ := hR' (F^[k₀] x) hne hk₀ j
    rw [← Function.iterate_add_apply, add_comm j k₀] at h1 h2
    exact ⟨h1, h2⟩
  -- `k V^M → 1/c`
  have hkV : Tendsto (fun k : ℕ => (k : ℝ) * V (F^[k] x) ^ M) atTop (𝓝 c⁻¹) := by
    refine (hAk.inv₀ hc0.ne').congr fun k => ?_
    simp only [hA, inv_div, div_inv_eq_mul]
  -- `‖y‖²/V(y) → 1`
  have hratio : Tendsto (fun y : ℝ² => ‖y‖ ^ 2 / V y) (𝓝[≠] 0) (𝓝 1) := by
    have h1 := ((nfSq_sub hU).trans_isLittleO (isLittleO_norm_pow_norm_pow (E' := ℝ²)
      (by norm_num : 2 < 3))).mono (nhdsWithin_le_nhds (s := {0}ᶜ))
    have h2 := h1.tendsto_div_nhds_zero
    have h3 : Tendsto (fun y : ℝ² => V y / ‖y‖ ^ 2) (𝓝[≠] 0) (𝓝 1) := by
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
  have hy0' : Tendsto (fun k => F^[k] x) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy0, Eventually.of_forall fun k => (hR0 x hx0 hxδ k).1⟩
  have hr := (hratio.comp hy0').pow M
  rw [one_pow] at hr
  have := hkV.mul hr
  rw [mul_one] at this
  rw [show (1 : ℝ) / c = c⁻¹ from one_div c]
  refine ⟨hy0, this.congr fun k => ?_⟩
  simp only [Function.comp_apply]
  have hv := hVk k
  rw [div_pow, pow_mul]
  field_simp

/-- **The lower bound `c/k` is not uniform in the initial point.** For a map with `F(x) → 0` as
`x → 0` and `M ≥ 1` there are no `c, δ > 0` with `c ≤ k ‖Fᵏ x‖^{2M}` for all `0 < ‖x‖ < δ` and
`k ≥ 1`: already `‖F x‖^{2M} → 0`. The uniform lower bound is
`V(Fᵏ x)^{−M} ≤ V(x)^{−M} + (1 + ε) M |ρ_M| k` (`ns_rate`). -/
@[tmio T, powerlib_foundation] theorem not_uniform_lower_rate {F : ℝ² → ℝ²}
    (hF : Tendsto F (𝓝 0) (𝓝 0)) {M : ℕ} (hM : 1 ≤ M) :
    ¬ ∃ c > 0, ∃ δ > 0, ∀ x : ℝ², x ≠ 0 → ‖x‖ < δ → ∀ k : ℕ, 1 ≤ k →
      c ≤ (k : ℝ) * ‖F^[k] x‖ ^ (2 * M) := by
  rintro ⟨c, hc, δ, hδ, h⟩
  have hp : Tendsto (fun x => ‖F x‖ ^ (2 * M)) (𝓝 (0 : ℝ²)) (𝓝 0) := by
    have := (hF.norm).pow (2 * M)
    rwa [norm_zero, zero_pow (by omega)] at this
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hp.eventually (gt_mem_nhds hc))
  set t := min r δ / 2 with ht
  have ht0 : 0 < t := by positivity
  set x : ℝ² := EuclideanSpace.single 0 t with hx
  have hnx : ‖x‖ = t := by simp [hx, ht0.le]
  have htr : t < r := by have := min_le_left r δ; rw [ht]; linarith
  have htδ : t < δ := by have := min_le_right r δ; rw [ht]; linarith
  have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hnx; exact ht0.ne' hnx.symm
  have h1 := h x hx0 (by rw [hnx]; exact htδ) 1 le_rfl
  have h2 := hball (show dist x 0 < r by rw [dist_zero_right, hnx]; exact htr)
  simp only [Function.iterate_one, Nat.cast_one, one_mul] at h1
  linarith

/-- **A first negative radial coefficient excludes exponential stability.** Under the hypotheses
of `ns_rate`, `0` is not locally exponentially stable: `V(Fᵏ x)^{−M}` grows at most linearly in
`k`, so `‖Fᵏ x‖` cannot decay geometrically. -/
@[tmio T, powerlib_foundation] theorem not_locallyExponentiallyStable_of_rate (hμ : ‖μ‖ = 1)
    (hU : OrdGE 2 (U - X 0)) (ha0 : a 0 = μ) (hstep : F =O[𝓝 0] fun x => ‖x‖)
    (hconj : (fun x : ℝ² => ev U (Map.cplx (F x)) - ev (nfPoly a K) (ev U (Map.cplx x)))
      =O[𝓝 0] fun x => ‖x‖ ^ (N + 1))
    (hM : 1 ≤ M) (hMN : 2 * M + 1 ≤ N) (hρ : ∀ m, 1 ≤ m → m < M → radialCoeff a K m = 0)
    (hneg : radialCoeff a K M < 0) : ¬ Map.LocallyExponentiallyStable F 0 := by
  rintro ⟨r, C, q, hr, hC, hq0, hq1, hexp⟩
  obtain ⟨δ, hδ, hR⟩ := ns_rate hμ hU ha0 hstep hconj hM hMN hρ hneg (ε := 1 / 2) (by norm_num)
    (by norm_num)
  set t := min r δ / 2 with ht
  have ht0 : 0 < t := by positivity
  set x : ℝ² := EuclideanSpace.single 0 t with hx
  have hnx : ‖x‖ = t := by simp [hx, ht0.le]
  have htr : t < r := by have := min_le_left r δ; rw [ht]; linarith
  have htδ : t < δ := by have := min_le_right r δ; rw [ht]; linarith
  have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hnx; exact ht0.ne' hnx.symm
  set c : ℝ := M * -radialCoeff a K M with hc
  set A₀ := (nfSq U x ^ M)⁻¹ with hA₀
  set B : ℝ := (4 * C ^ 2 * t ^ 2) ^ M with hB
  -- `1 ≤ (A₀ + 2 c k) B (q^{2M})^k` for every `k`
  have hk : ∀ k : ℕ, 1 ≤ (A₀ + 2 * c * k) * B * (q ^ (2 * M)) ^ k := by
    intro k
    obtain ⟨hk0, hlow, hup, -, h2⟩ := hR x hx0 (by rw [hnx]; exact htδ) k
    have hVpos : 0 < nfSq U (F^[k] x) := by
      have : 0 < ‖F^[k] x‖ := norm_pos_iff.mpr hk0
      nlinarith
    have he := hexp x (by rw [sub_zero, hnx]; exact htr) k
    rw [sub_zero, sub_zero, hnx] at he
    have hV : nfSq U (F^[k] x) ≤ 4 * C ^ 2 * t ^ 2 * (q ^ 2) ^ k := by
      calc nfSq U (F^[k] x) ≤ 4 * ‖F^[k] x‖ ^ 2 := hup
        _ ≤ 4 * (C * q ^ k * t) ^ 2 := by gcongr
        _ = 4 * C ^ 2 * t ^ 2 * (q ^ 2) ^ k := by ring
    have hVM : nfSq U (F^[k] x) ^ M ≤ B * (q ^ (2 * M)) ^ k := by
      calc nfSq U (F^[k] x) ^ M ≤ (4 * C ^ 2 * t ^ 2 * (q ^ 2) ^ k) ^ M :=
            pow_le_pow_left₀ hVpos.le hV M
        _ = B * (q ^ (2 * M)) ^ k := by
            rw [hB, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, show 2 * (k * M) = 2 * M * k by ring]
    have hAk : (nfSq U (F^[k] x) ^ M)⁻¹ ≤ A₀ + 2 * c * k := by
      have hc0 : 0 ≤ c := by
        have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        rw [hc]; nlinarith
      have : (1 + 1 / 2) * c * k ≤ 2 * c * k := by
        have := Nat.cast_nonneg (α := ℝ) k; nlinarith
      linarith
    have hp : 0 < nfSq U (F^[k] x) ^ M := pow_pos hVpos M
    calc (1 : ℝ) = (nfSq U (F^[k] x) ^ M)⁻¹ * nfSq U (F^[k] x) ^ M := by
          rw [inv_mul_cancel₀ hp.ne']
      _ ≤ (A₀ + 2 * c * k) * (B * (q ^ (2 * M)) ^ k) := by
          apply mul_le_mul hAk hVM hp.le
          have : 0 ≤ (nfSq U (F^[k] x) ^ M)⁻¹ := (inv_pos.mpr hp).le
          linarith
      _ = (A₀ + 2 * c * k) * B * (q ^ (2 * M)) ^ k := by ring
  -- but the right side tends to `0`
  have hq' : 0 ≤ q ^ (2 * M) := pow_nonneg hq0 _
  have hq'1 : q ^ (2 * M) < 1 := pow_lt_one₀ hq0 hq1 (by omega)
  have hlim : Tendsto (fun k : ℕ => (A₀ + 2 * c * k) * B * (q ^ (2 * M)) ^ k) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hq' hq'1).const_mul (A₀ * B)
    have h2 := (tendsto_self_mul_const_pow_of_lt_one hq' hq'1).const_mul (2 * c * B)
    have := h1.add h2
    rw [mul_zero, mul_zero, add_zero] at this
    refine this.congr fun k => ?_
    ring
  have := (hlim.eventually (gt_mem_nhds one_pos)).exists
  obtain ⟨k, hk'⟩ := this
  linarith [hk k]

/-- **The first negative radial coefficient is unique.** If `U, a, K` and `U', a', K'` are two
normal forms of the same planar map `F` (each with the hypotheses of `ns_rate`) whose first
nonvanishing radial coefficients `ρ_M(a)`, `ρ_{M'}(a')` are negative, then `M = M'` and
`ρ_M(a) = ρ_M(a')`: both are read off the rate `k ‖Fᵏ x‖^{2M} → 1/(M |ρ_M|)` of the same orbit. -/
@[tmio T, powerlib_foundation] theorem radialCoeff_unique_of_neg (hμ : ‖μ‖ = 1)
    (hstep : F =O[𝓝 0] fun x => ‖x‖)
    (hU : OrdGE 2 (U - X 0)) (ha0 : a 0 = μ)
    (hconj : (fun x : ℝ² => ev U (Map.cplx (F x)) - ev (nfPoly a K) (ev U (Map.cplx x)))
      =O[𝓝 0] fun x => ‖x‖ ^ (N + 1))
    (hM : 1 ≤ M) (hMN : 2 * M + 1 ≤ N) (hρ : ∀ m, 1 ≤ m → m < M → radialCoeff a K m = 0)
    (hneg : radialCoeff a K M < 0)
    {U' : MvPolynomial (Fin 2) ℂ} {a' : ℕ → ℂ} {K' N' M' : ℕ} (hU' : OrdGE 2 (U' - X 0))
    (ha0' : a' 0 = μ)
    (hconj' : (fun x : ℝ² => ev U' (Map.cplx (F x)) - ev (nfPoly a' K') (ev U' (Map.cplx x)))
      =O[𝓝 0] fun x => ‖x‖ ^ (N' + 1))
    (hM' : 1 ≤ M') (hMN' : 2 * M' + 1 ≤ N') (hρ' : ∀ m, 1 ≤ m → m < M' → radialCoeff a' K' m = 0)
    (hneg' : radialCoeff a' K' M' < 0) :
    M = M' ∧ radialCoeff a K M = radialCoeff a' K' M' := by
  obtain ⟨δ, hδ, h1⟩ := ns_rate_tendsto hμ hU ha0 hstep hconj hM hMN hρ hneg
  obtain ⟨δ', hδ', h2⟩ := ns_rate_tendsto hμ hU' ha0' hstep hconj' hM' hMN' hρ' hneg'
  set t := min δ δ' / 2 with ht
  have ht0 : 0 < t := by positivity
  set x : ℝ² := EuclideanSpace.single 0 t with hx
  have hnx : ‖x‖ = t := by simp [hx, ht0.le]
  have htδ : t < δ := by have := min_le_left δ δ'; rw [ht]; linarith
  have htδ' : t < δ' := by have := min_le_right δ δ'; rw [ht]; linarith
  have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hnx; exact ht0.ne' hnx.symm
  obtain ⟨hy0, hl⟩ := h1 x hx0 (by rw [hnx]; exact htδ)
  obtain ⟨-, hl'⟩ := h2 x hx0 (by rw [hnx]; exact htδ')
  have hc : 0 < 1 / ((M : ℝ) * -radialCoeff a K M) := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    have := mul_pos this (neg_pos.mpr hneg); positivity
  have hc' : 0 < 1 / ((M' : ℝ) * -radialCoeff a' K' M') := by
    have : (0 : ℝ) < M' := by exact_mod_cast hM'
    have := mul_pos this (neg_pos.mpr hneg'); positivity
  have hn0 : Tendsto (fun k => ‖F^[k] x‖) atTop (𝓝 0) := by
    simpa using hy0.norm
  have hpow : ∀ n : ℕ, 1 ≤ n → Tendsto (fun k => ‖F^[k] x‖ ^ n) atTop (𝓝 0) := fun n hn => by
    have := hn0.pow n; rwa [zero_pow (by omega)] at this
  have hsplit : ∀ i j : ℕ, i ≤ j → ∀ k : ℕ, (k : ℝ) * ‖F^[k] x‖ ^ (2 * j) =
      ((k : ℝ) * ‖F^[k] x‖ ^ (2 * i)) * ‖F^[k] x‖ ^ (2 * (j - i)) := by
    intro i j hij k; rw [mul_assoc, ← pow_add]; congr 2; omega
  have hMM : M = M' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := (hl.mul (hpow (2 * (M' - M)) (by omega))).congr fun k => (hsplit M M' h.le k).symm
      rw [mul_zero] at this
      exact hc'.ne' (tendsto_nhds_unique hl' this)
    · have := (hl'.mul (hpow (2 * (M - M')) (by omega))).congr fun k => (hsplit M' M h.le k).symm
      rw [mul_zero] at this
      exact hc.ne' (tendsto_nhds_unique hl this)
  subst hMM
  have he := tendsto_nhds_unique hl hl'
  refine ⟨rfl, ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [div_eq_div_iff (by nlinarith) (by nlinarith)] at he
  nlinarith

/-- **From the expansion to the conjugacy of the map.** If `cplx(F x) = Pf(cplx x) + O(‖x‖^{N+1})`
with `Pf = μ z + O(|z|²)` and `U ∘ Pf = G ∘ U + O(|z|^{N+1})` for a near-identity `U`, then
`F = O(‖x‖)` and `U(cplx(F x)) − G(U(cplx x)) = O(‖x‖^{N+1})`. -/
@[tmio T, powerlib_foundation] theorem conj_of_expansion {Pf : MvPolynomial (Fin 2) ℂ}
    (hPf : OrdGE 2 (Pf - C μ * X 0))
    (hF : (fun x : ℝ² => Map.cplx (F x) - ev Pf (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ (N + 1))
    (hU : OrdGE 2 (U - X 0))
    (hconj : (fun z => ev U (ev Pf z) - ev (nfPoly a K) (ev U z)) =O[𝓝 0]
      fun z => ‖z‖ ^ (N + 1)) :
    F =O[𝓝 0] (fun x => ‖x‖) ∧
      (fun x : ℝ² => ev U (Map.cplx (F x)) - ev (nfPoly a K) (ev U (Map.cplx x))) =O[𝓝 0]
        fun x => ‖x‖ ^ (N + 1) := by
  have hPf1 : OrdGE 1 Pf := by
    have := ((ordGE_X 0).C_mul μ).add (hPf.mono one_le_two)
    rwa [add_sub_cancel] at this
  have hU1 : OrdGE 1 U := by
    have := (ordGE_X 0).add (hU.mono one_le_two)
    rwa [add_sub_cancel] at this
  have hc : (fun x : ℝ² => Map.cplx x) =O[𝓝 0] fun x => ‖x‖ :=
    IsBigO.of_bound 1 (Eventually.of_forall fun x => by rw [Map.norm_cplx, norm_norm, one_mul])
  have hc0 : Tendsto (fun x : ℝ² => Map.cplx x) (𝓝 0) (𝓝 0) :=
    hc.trans_tendsto (tendsto_norm_zero (E := ℝ²))
  have hPc : (fun x : ℝ² => ev Pf (Map.cplx x)) =O[𝓝 0] fun x => ‖x‖ :=
    (isBigO_ev hPf1 hc hc0).congr_right fun x => pow_one _
  have hPc0 : Tendsto (fun x : ℝ² => ev Pf (Map.cplx x)) (𝓝 0) (𝓝 0) := tendsto_ev hPf1 hc0
  have hFO' : (fun x : ℝ² => Map.cplx (F x)) =O[𝓝 0] fun x => ‖x‖ :=
    (hF.trans ((Dynamics.isBigO_pow_of_tendsto tendsto_norm_zero
      (by omega : 1 ≤ N + 1)).congr_right fun x => pow_one _)).add hPc |>.congr_left
        fun x => sub_add_cancel _ _
  have hFO : F =O[𝓝 0] fun x => ‖x‖ :=
    (IsBigO.of_bound 1 (Eventually.of_forall fun x => by rw [← Map.norm_cplx, one_mul])).trans
      hFO'
  have hFc0 : Tendsto (fun x : ℝ² => Map.cplx (F x)) (𝓝 0) (𝓝 0) :=
    hFO'.trans_tendsto (tendsto_norm_zero (E := ℝ²))
  refine ⟨hFO, ?_⟩
  have h1 := isBigO_ev_sub_pow hU1 le_rfl hFO' hPc hFc0 hPc0 hF
  rw [show 1 - 1 + (N + 1) = N + 1 by omega] at h1
  have h2 : (fun x : ℝ² => ev U (ev Pf (Map.cplx x)) - ev (nfPoly a K) (ev U (Map.cplx x)))
      =O[𝓝 0] fun x => ‖x‖ ^ (N + 1) :=
    (hconj.comp_tendsto hc0).congr_right fun x => by simp only [Function.comp_apply,
      Map.norm_cplx]
  exact (h1.add h2).congr_left fun x => by ring

/-- **The rate from the expansion.** Let `cplx(F x) = Pf(cplx x) + O(‖x‖^{N+1})`,
`Pf = μ z + O(|z|²)`, `|μ| = 1`, `μᵐ ≠ 1` for `1 ≤ m ≤ N + 1`. Then the normal form `U, a` of
`Map.NeimarkSackerHigher.exists_normalForm` has, at every first negative radial coefficient
`ρ_M` (`2M + 1 ≤ N`), the algebraic rate: orbits starting at `0 < ‖x‖ < δ` satisfy
`k ‖Fᵏ x‖^{2M} → 1/(M |ρ_M|)`; and `0` is not locally exponentially stable. -/
@[tmio T, powerlib_foundation] theorem ns_rate_of_expansion (hμ : ‖μ‖ = 1) (hN : 1 ≤ N)
    (hres : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → μ ^ m ≠ 1) {Pf : MvPolynomial (Fin 2) ℂ}
    (hPf : OrdGE 2 (Pf - C μ * X 0))
    (hF : (fun x : ℝ² => Map.cplx (F x) - ev Pf (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ (N + 1)) :
    ∃ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ), OrdGE 2 (U - X 0) ∧ a 0 = μ ∧
      (fun z => ev U (ev Pf z) - ev (nfPoly a N) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1)) ∧
      ∀ M : ℕ, 1 ≤ M → 2 * M + 1 ≤ N → (∀ m, 1 ≤ m → m < M → radialCoeff a N m = 0) →
        radialCoeff a N M < 0 →
          (∃ δ > 0, ∀ x : ℝ², x ≠ 0 → ‖x‖ < δ →
            Tendsto (fun k : ℕ => (k : ℝ) * ‖F^[k] x‖ ^ (2 * M)) atTop
              (𝓝 (1 / (M * -radialCoeff a N M)))) ∧
          ¬ Map.LocallyExponentiallyStable F 0 := by
  obtain ⟨U, a, hU, ha0, -, R, hR, hid⟩ := exists_normalForm hμ hN hres hPf
  have hz : (fun z : ℂ => z) =O[𝓝 0] fun z => ‖z‖ := (isBigO_refl _ _).norm_right
  have hconjP : (fun z => ev U (ev Pf z) - ev (nfPoly a N) (ev U z)) =O[𝓝 0]
      fun z => ‖z‖ ^ (N + 1) := by
    simp_rw [hid]; exact isBigO_ev hR hz tendsto_id
  obtain ⟨hstep, hconj⟩ := conj_of_expansion hPf hF hU hconjP
  refine ⟨U, a, hU, ha0, hconjP, fun M hM hMN hρ hneg => ⟨?_, ?_⟩⟩
  · obtain ⟨δ, hδ, h⟩ := ns_rate_tendsto hμ hU ha0 hstep hconj hM hMN hρ hneg
    exact ⟨δ, hδ, fun x hx0 hxδ => (h x hx0 hxδ).2⟩
  · exact not_locallyExponentiallyStable_of_rate hμ hU ha0 hstep hconj hM hMN hρ hneg

/-- **The rate `|z_k|² ~ 1/(2 |ℓ₁| k)`.** For a planar map with the expansion
`cplx(F x) = Pf(cplx x) + O(‖x‖^{N+1})`, `N ≥ 3`, `Pf = μ z + O(|z|²)`, `|μ| = 1`, `μᵐ ≠ 1` for
`1 ≤ m ≤ N + 1`: the normal form `U, a` of `Map.NeimarkSackerHigher.exists_normalForm` with
`c₁ = a₁` and `ℓ₁ = Re(μ̄ c₁) < 0` gives `k ‖Fᵏ x‖² → 1/(2 |ℓ₁|)` for every orbit starting at
`0 < ‖x‖ < δ` (`ρ₁ = 2 ℓ₁`, `ns_rate_of_expansion` with `M = 1`). -/
@[tmio T, powerlib_foundation] theorem ns_rate_first (hμ : ‖μ‖ = 1) (hN : 3 ≤ N)
    (hres : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 → μ ^ m ≠ 1) {Pf : MvPolynomial (Fin 2) ℂ}
    (hPf : OrdGE 2 (Pf - C μ * X 0))
    (hF : (fun x : ℝ² => Map.cplx (F x) - ev Pf (Map.cplx x)) =O[𝓝 0]
      fun x => ‖x‖ ^ (N + 1)) :
    ∃ (U : MvPolynomial (Fin 2) ℂ) (a : ℕ → ℂ), OrdGE 2 (U - X 0) ∧ a 0 = μ ∧
      (fun z => ev U (ev Pf z) - ev (nfPoly a N) (ev U z)) =O[𝓝 0] (fun z => ‖z‖ ^ (N + 1)) ∧
      ((conj μ * a 1).re < 0 → ∃ δ > 0, ∀ x : ℝ², x ≠ 0 → ‖x‖ < δ →
        Tendsto (fun k : ℕ => (k : ℝ) * ‖F^[k] x‖ ^ 2) atTop
          (𝓝 (1 / (2 * -(conj μ * a 1).re)))) := by
  obtain ⟨U, a, hU, ha0, hconjP, hv⟩ := ns_rate_of_expansion hμ (by omega) hres hPf hF
  refine ⟨U, a, hU, ha0, hconjP, fun hl => ?_⟩
  have h1 : radialCoeff a N 1 = 2 * (conj μ * a 1).re := by
    rw [radialCoeff_one a (by omega), ha0]
  obtain ⟨⟨δ, hδ, h⟩, -⟩ := hv 1 le_rfl (by omega) (fun m hm hm1 => absurd hm1 (by omega))
    (by rw [h1]; linarith)
  refine ⟨δ, hδ, fun x hx0 hxδ => ?_⟩
  have := h x hx0 hxδ
  rw [h1] at this
  convert this using 3
  push_cast
  ring

end Rate

end powerlib.Map.NeimarkSackerRate
