import theorem.ParametricResonance.ForcedOrbitFloquet
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # The forced orbit and its Floquet multipliers for a smooth vector field with a periodic input

`ForcedOrbitFloquet` takes the forced system `ẏ = A y + ε b(t) + N_ε(t, y)` and the Jacobian
`J_ε(t, y)` with explicit estimates. This file derives all of them from a single hypothesis: the
vector field `F(x, w)` is `C³` at an equilibrium `F(x₀, w₀) = 0`, its input `w` lies in a real
normed space `W` (a scalar input `W = ℝ`, a multi-channel input `W = ℝ^U`) and is driven by
`w₀ + ε d(t)` with a continuous `2π/ω`-periodic `d`, and the state matrix is perturbed by `ε A₀'`.
Then `A = ∂ₓF(q₀)`, `b = ∂_wF(q₀) d(t)`, `D_x = D_x(∂ₓF)(q₀)` and
`D_u = A₀' + D_w(∂ₓF)(q₀) d(t)`. When the drive acts harmonically to first order,
`∂_wF d(t) = Re{β e^{jωt}}` and `D_w(∂ₓF) d(t) = Re{G e^{jωt}}`, the first-order criterion
`|g/2| ≶ |λ₁|` with `A₁ = D_x(∂ₓF)(q₀) z + G` (`z` the first-order forced response,
`(jωI − A₀) z = β`) decides the Floquet multipliers of the variational equation of the actual
forced orbit. A scalar input with the drive `V̂ cos ωt` is the case `β = V̂ ∂_wF(q₀)`,
`G = V̂ D_w(∂ₓF)(q₀)` (`cos_drive`); the phasor drive `Re{ŵ e^{jωt}}` of a multi-channel input is
`harm_drive` (`SmoothForcedOrbitVec`). The derivatives of a concrete model are identified from
directional derivatives along lines (real or complexified), and real modal coordinates are built
from the critical eigenvectors (`BlockAveraging.modal_of_basis`, `StableBasis`).

Model boundary.
* `F : ℝ^X × W → ℝ^X` (finite `X`, sup norms, `W` a real normed space), `ContDiffAt ℝ 3 F q₀`,
  `F q₀ = 0`; drive `w₀ + ε d(t)` with `d` continuous and `2π/ω`-periodic; state perturbation
  `ε A₀'` with a constant real `A₀'`.
* The Floquet statements take the eigenvectors `r`, `u` (`u r = 1`) of the pair `±jΩ` of
  `∂ₓF(q₀)` (drive at `2Ω`) and the existence of real modal coordinates with critical columns `r`,
  rows `u` and a stable block `A_s` with one-period spectral radius `ρ(e^{TA_s}) < 1`
  (`T = π/Ω`). They are supplied by `BlockAveraging.modal_of_basis` (a basis of the stable
  subspace), `BlockAveraging.stable_modal_three` (three-state cores with a real pole `λ₃ < 0`),
  `stable_modal_of_eig` (`StableBasis`: a basis-free spectral condition) or
  `stable_modal_of_hurwitz` (`StableHurwitz`: all other eigenvalues in the open left half plane).
* The exponential stability of the nonlinear solutions near the orbit is derived from the
  multipliers in `SmoothOrbitStability`; parameter changes `p → p + εp₁` and limiters inactive at
  the operating point are covered by `FieldTransfer`.

Source: technical report `GFM_five_unified_A0A1_Gamma` (2026-11-07, "五类构网型变流器参数振荡的
统一元素级比较：A₀、A₁ 与 Γ") §2.1–§2.2 (`J_p = A₀ + ε Re{A₁ e^{jω_p t}}` along the forced
trajectory, `A₁ = Σ (∂A/∂x_l) z_l + G û`, `g_m = l_mᴴ A₁ r_m*`, first-order averaging).

Results.
* `exists_lipschitz_ball`, `two_point_remainder`, `quad_remainder` — a `C²` map has a Lipschitz
  derivative on a closed ball, the two-point remainder
  `‖G(a + h) − G(a + h') − DG(a)(h − h')‖ ≤ K max(‖h‖, ‖h'‖) ‖h − h'‖` and the quadratic Taylor
  remainder (its case `h' = 0`) uniform over base points of it; first-order Taylor bounds follow
  with Mathlib's `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'`.
* `taylor_line`, `taylor_lip` — Taylor bounds of any order `d`: along a segment, and
  `‖G(q₀ + h) − ∑_{k ≤ d} DᵏG(q₀)[h, …, h]/k!‖ ≤ L‖h‖^{d+1}` from a `DᵈG` that is `L`-Lipschitz at
  `q₀`; `taylor_split_lip` — the split form for `h = h₁ + h₂` (`h₂` counted twice) with the
  remainder `L'‖h₂‖^{m+1} + ∑_{j ≤ m} L_j‖h₁‖^{N−2j+1}‖h₂‖ʲ/j!`; `exists_taylor_ball`,
  `exists_split_ball` — both on a ball for a `C^{d+1}` (`C^{N+1}`) map. The nested derivatives
  `fderiv ℝ (fderiv ℝ G)`, … are recovered with Mathlib's `iteratedFDeriv_succ_apply_right`.
* `jacX`, `matX`, `matX_mulVec`, `smDx`, `smMwV`, `norm_prod_zero`, `continuous_toMatrix`,
  `smBV`, `smNV`, `smJV`, `smDuV`, `smNV_rhs` — the forced system of a smooth field with the drive
  `d`; `smooth_estimates_vec` — every estimate of `forced_orbit` and `orbit_variational`
  (`ContinuousOn` on `ℝ × {‖y‖ ≤ ρ}`, Lipschitz and Taylor bounds); `smooth_estimates_family` —
  the same for a family of fields `F_p` (`p ∈ S`) from one radius and one Lipschitz constant of
  `DF_p` and `D(∂ₓF_p)` on the balls around `q₀(p)` and bounds `M_A ≥ ‖A₀'‖`,
  `D_B ≥ ‖D(∂ₓF_p)(q₀(p))‖`: the constants `K, ρ, ε₀, K_J, K_D` are the same for every `p`
  (`smooth_estimates_vec` is the case of a constant family); `smooth_link_vec` — the harmonic
  data (pointwise identities, so they hold at each `p` of a family).
* `smooth_orbit_floquet_stable_vec`, `smooth_orbit_floquet_unstable_vec` — end-to-end for a `C³`
  field from the critical eigen-data and modal coordinates.
* `smM1`, `smJ`, `smA1`, `cos_drive` — a scalar input driven by `V̂ cos ωt`;
  `toMatrix_fderiv_jacX` — `D(∂ₓF)(q) h = D_x(∂ₓF)(q) h_x + h_w D_w(∂ₓF)(q)`. The scalar layer
  `smB`, `smN`, `smDu`, `smN_rhs`, `smooth_estimates`, `smooth_link`,
  `smooth_orbit_floquet_stable`, `smooth_orbit_floquet_unstable` consists of corollaries of the
  `_vec` layer at that drive: `cos_drive_data` identifies `smB`, `smN`, `smDu` with `smBV`,
  `smNV`, `smDuV`, and the theorems are `smNV_rhs`, `smooth_estimates_vec`, `smooth_link_vec`,
  `smooth_orbit_floquet_stable_vec`, `smooth_orbit_floquet_unstable_vec` for it. It is kept as the
  interface of the scalar-drive modules (`ForcedOrbitSecond` and its successors).
* `matX_of_line`, `fderivW_of_lineV`, `hasDerivAt_matX_line`, `smDx_of_line`, `smMwV_of_line` —
  the derivatives from directional derivatives along lines (Mathlib's
  `HasFDerivAt.hasLineDerivAt`); `fderivW_of_line`, `smM1_of_line` — along `w₀ + t` for a scalar
  input.
* `matX_of_slice` — the partial Jacobian of a field that agrees with another one on the state
  slice up to a shift of the state and an additive constant.
* `ofv`, `hasDerivAt_ofv`, `matX_of_lift`, `fderivW_of_lift`, `smDx_of_lift`, `smM1_of_lift`,
  `DxC_of_lift`, `hasDerivAt_conj_entries`, `map_ofReal_mulVec_ofv` — the derivatives from
  complexified directional derivatives (`Dynamics.hasDerivAt_mulVec` over `ℂ`; eventually along
  the line for the second derivatives).

Corrections.
None: an extension (the first-order criterion for the actual forced orbit of a smooth model).

Family and connection conclusions.
None: static evidence on smooth periodically forced ODEs (forced orbit, Floquet multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.ForcedOrbit
open Complex Matrix Set Filter Topology Metric
open scoped Matrix.Norms.Operator
open Transform (complexSymm)
open TwoToOne (modReal)
open BlockAveraging (expS physLeft physRight)

/-! ### Taylor estimates from a Lipschitz derivative -/

section Lipschitz

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- A `C²` map has, on a closed ball, a Lipschitz derivative. -/
@[tmio T, powerlib_foundation] theorem exists_lipschitz_ball {G : P → V} {q0 : P}
    (hG : ContDiffAt ℝ 2 G q0) :
    ∃ R K, 0 < R ∧ 0 ≤ K ∧ (∀ q ∈ closedBall q0 R, HasFDerivAt G (fderiv ℝ G q) q) ∧
      ∀ q ∈ closedBall q0 R, ∀ q' ∈ closedBall q0 R,
        ‖fderiv ℝ G q - fderiv ℝ G q'‖ ≤ K * ‖q - q'‖ := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ G) q0 := hG.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  have h2 : ∀ᶠ q in 𝓝 q0, ContDiffAt ℝ 2 G q := hG.eventually (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem ht h2)
  have hsub : closedBall q0 (δ / 2) ⊆ ball q0 δ := closedBall_subset_ball (by linarith)
  refine ⟨δ / 2, K, by positivity, K.2, fun q hq => ?_, fun q hq q' hq' => ?_⟩
  · have hc : ContDiffAt ℝ 2 G q := (hball (hsub hq)).2
    exact (hc.differentiableAt (by norm_num)).hasFDerivAt
  · have := hK.dist_le_mul q (hball (hsub hq)).1 q' (hball (hsub hq')).1
    rwa [dist_eq_norm, dist_eq_norm] at this

/-- **Two-point Taylor remainder from a Lipschitz derivative.** If `G` has derivative
`fderiv G` on the closed ball `B(q₀, R)`, `K`-Lipschitz there, and the ball of radius
`max(‖h‖, ‖h'‖)` about `a` lies in it, then
`‖G(a + h) − G(a + h') − DG(a)(h − h')‖ ≤ K max(‖h‖, ‖h'‖) ‖h − h'‖`. -/
@[tmio T, powerlib_foundation] theorem two_point_remainder {G : P → V} {q0 : P} {R K : ℝ}
    (hK : 0 ≤ K) (hd : ∀ q ∈ closedBall q0 R, HasFDerivAt G (fderiv ℝ G q) q)
    (hl : ∀ q ∈ closedBall q0 R, ∀ q' ∈ closedBall q0 R,
      ‖fderiv ℝ G q - fderiv ℝ G q'‖ ≤ K * ‖q - q'‖)
    {a h h' : P} (hsub : closedBall a (max ‖h‖ ‖h'‖) ⊆ closedBall q0 R) :
    ‖G (a + h) - G (a + h') - fderiv ℝ G a (h - h')‖ ≤ K * max ‖h‖ ‖h'‖ * ‖h - h'‖ := by
  set m := max ‖h‖ ‖h'‖ with hm
  have ha : a ∈ closedBall q0 R := hsub (mem_closedBall_self (le_max_of_le_left (norm_nonneg h)))
  have hmem : ∀ k : P, ‖k‖ ≤ m → a + k ∈ closedBall a m := fun k hk => by
    simpa [mem_closedBall, dist_eq_norm] using hk
  have h1 := (convex_closedBall a m).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := G) (φ := fderiv ℝ G a) (C := K * m)
    (fun q hq => (hd q (hsub hq)).hasFDerivWithinAt)
    (fun q hq => (hl q (hsub hq) a ha).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hq) hK))
    (hmem h' (le_max_right _ _)) (hmem h (le_max_left _ _))
  rwa [add_sub_add_left_eq_sub] at h1

/-- The quadratic Taylor remainder at any base point of the ball: `two_point_remainder` at
`h' = 0`. -/
@[tmio T, powerlib_foundation] theorem quad_remainder {G : P → V} {q0 : P} {R K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ q ∈ closedBall q0 R, HasFDerivAt G (fderiv ℝ G q) q)
    (hl : ∀ q ∈ closedBall q0 R, ∀ q' ∈ closedBall q0 R,
      ‖fderiv ℝ G q - fderiv ℝ G q'‖ ≤ K * ‖q - q'‖)
    {a h : P} (hsub : closedBall a ‖h‖ ⊆ closedBall q0 R) :
    ‖G (a + h) - G a - fderiv ℝ G a h‖ ≤ K * ‖h‖ ^ 2 := by
  have h1 := two_point_remainder (a := a) (h := h) (h' := 0) hK hd hl
    (by rwa [norm_zero, max_eq_left (norm_nonneg h)])
  rwa [norm_zero, max_eq_left (norm_nonneg h), add_zero, sub_zero, mul_assoc, ← sq] at h1

open scoped Nat in
/-- **Taylor bound along a segment, any order.** If `f k` has the derivative `f (k + 1)` on
`[0, 1]` for `k < d` and `‖f d s − f d 0‖ ≤ M s` there, then
`‖f 0 1 − ∑_{k ≤ d} f k 0 / k!‖ ≤ M` (induction on `d`: the mean value inequality for
`s ↦ f 0 s − ∑_{k ≤ d} (sᵏ/k!) f k 0`, whose derivative is bounded by the case `d − 1` for
`f (· + 1)`). -/
@[tmio T, powerlib_foundation] theorem taylor_line {f : ℕ → ℝ → V} {d : ℕ} {M : ℝ}
    (hf : ∀ k < d, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (f k) (f (k + 1) s) s)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖f d s - f d 0‖ ≤ M * s) :
    ‖f 0 1 - ∑ k ∈ Finset.range (d + 1), (k ! : ℝ)⁻¹ • f k 0‖ ≤ M := by
  suffices H : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖f 0 t - ∑ k ∈ Finset.range (d + 1), (t ^ k / (k ! : ℝ)) • f k 0‖ ≤ M * t ^ (d + 1) by
    simpa using H 1 ⟨zero_le_one, le_rfl⟩
  induction d generalizing f with
  | zero => intro t ht; simpa using hb t ht
  | succ d ih =>
    intro t ht
    have hM : 0 ≤ M := by
      have := hb 1 ⟨zero_le_one, le_rfl⟩
      rw [mul_one] at this
      exact (norm_nonneg _).trans this
    have ih' := ih (f := fun k => f (k + 1)) (fun k hk s hs => hf (k + 1) (by omega) s hs) hb
    have hder : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt
        (fun s : ℝ => f 0 s - ∑ k ∈ Finset.range (d + 2), (s ^ k / (k ! : ℝ)) • f k 0)
        (f 1 s - ∑ k ∈ Finset.range (d + 1), (s ^ k / (k ! : ℝ)) • f (k + 1) 0) (Icc 0 t) s := by
      intro s hs
      have h1 := hf 0 (by omega) s ⟨hs.1, hs.2.trans ht.2⟩
      have hsum : HasDerivAt (fun s : ℝ => ∑ k ∈ Finset.range (d + 1),
          (s ^ (k + 1) / ((k + 1) ! : ℝ)) • f (k + 1) 0)
          (∑ k ∈ Finset.range (d + 1), (s ^ k / (k ! : ℝ)) • f (k + 1) 0) s := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        have := ((hasDerivAt_pow (k + 1) s).div_const ((k + 1)! : ℝ)).smul_const (f (k + 1) 0)
        convert this using 2
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      have e : (fun s : ℝ => ∑ k ∈ Finset.range (d + 2), (s ^ k / (k ! : ℝ)) • f k 0) =
          fun s : ℝ => ∑ k ∈ Finset.range (d + 1),
            (s ^ (k + 1) / ((k + 1) ! : ℝ)) • f (k + 1) 0 + f 0 0 :=
        funext fun s => by rw [Finset.sum_range_succ']; simp
      have h2 : HasDerivAt (fun s : ℝ => ∑ k ∈ Finset.range (d + 2), (s ^ k / (k ! : ℝ)) • f k 0)
          (∑ k ∈ Finset.range (d + 1), (s ^ k / (k ! : ℝ)) • f (k + 1) 0) s := by
        rw [e]; exact hsum.add_const _
      exact (h1.sub h2).hasDerivWithinAt
    have hbound : ∀ s ∈ Ico (0 : ℝ) t,
        ‖f 1 s - ∑ k ∈ Finset.range (d + 1), (s ^ k / (k ! : ℝ)) • f (k + 1) 0‖ ≤
          M * t ^ (d + 1) := by
      intro s hs
      refine (ih' s ⟨hs.1, hs.2.le.trans ht.2⟩).trans ?_
      gcongr
      exacts [hs.1, hs.2.le]
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hder hbound t ⟨ht.1, le_rfl⟩
    rw [pow_succ, ← mul_assoc]
    convert hmv using 2
    · simp [Finset.sum_range_succ' _ (d + 1)]
    · ring

/-- The derivative of `s ↦ DⁿG(q₀ + s h)[v]` is `Dⁿ⁺¹G(q₀ + s h)[h, v]`. -/
@[tmio T, powerlib_foundation] private theorem hasDerivAt_iteratedFDeriv_line {G : P → V} {n : ℕ}
    {q0 h : P} {s : ℝ} (hG : DifferentiableAt ℝ (iteratedFDeriv ℝ n G) (q0 + s • h))
    (v : Fin n → P) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ n G (q0 + s • h) v)
      (iteratedFDeriv ℝ (n + 1) G (q0 + s • h) (Fin.cons h v)) s := by
  have hl : HasDerivAt (fun s : ℝ => q0 + s • h) h s := by
    simpa using ((hasDerivAt_id s).smul_const h).const_add q0
  have h1 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => P) V v).hasFDerivAt.comp _
    hG.hasFDerivAt).comp_hasDerivAt s hl
  refine h1.congr_deriv ?_
  rw [iteratedFDeriv_succ_apply_left]
  simp

open scoped Nat in
/-- **Taylor bound of any order from a Lipschitz top derivative.** If `G, …, D^{d−1}G` are
differentiable on the ball `‖q − q₀‖ ≤ r` and `DᵈG` is Lipschitz at `q₀`
(`‖DᵈG(q) − DᵈG(q₀)‖ ≤ L ‖q − q₀‖`), then
`‖G(q₀ + h) − ∑_{k ≤ d} DᵏG(q₀)[h, …, h]/k!‖ ≤ L ‖h‖^{d+1}` for `‖h‖ ≤ r` (`taylor_line` along
`s ↦ q₀ + s h`; no symmetry of the derivatives is used). The nested derivatives
`fderiv ℝ (fderiv ℝ G)` and so on are those of `iteratedFDeriv_succ_apply_right`. -/
@[tmio T, powerlib_foundation] theorem taylor_lip {G : P → V} {q0 : P} {r L : ℝ} {d : ℕ}
    (hd : ∀ k < d, ∀ q ∈ closedBall q0 r, DifferentiableAt ℝ (iteratedFDeriv ℝ k G) q)
    (hL : ∀ q ∈ closedBall q0 r,
      ‖iteratedFDeriv ℝ d G q - iteratedFDeriv ℝ d G q0‖ ≤ L * ‖q - q0‖)
    {h : P} (hh : ‖h‖ ≤ r) :
    ‖G (q0 + h) - ∑ k ∈ Finset.range (d + 1), (k ! : ℝ)⁻¹ •
      iteratedFDeriv ℝ k G q0 (fun _ => h)‖ ≤ L * ‖h‖ ^ (d + 1) := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, q0 + s • h ∈ closedBall q0 r := fun s hs => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hh
  have hc : ∀ k, (Fin.cons h fun _ : Fin k => h) = fun _ : Fin (k + 1) => h := fun k => by
    funext l; refine Fin.cases ?_ (fun _ => ?_) l <;> simp
  have ht := taylor_line (f := fun k s => iteratedFDeriv ℝ k G (q0 + s • h) (fun _ => h))
    (d := d) (M := L * ‖h‖ ^ (d + 1)) (fun k hk s hs => by
      convert hasDerivAt_iteratedFDeriv_line (hd k hk _ (hmem s hs)) _ using 2
      exact (hc k).symm)
    (fun s hs => by
      simp only [zero_smul, add_zero]
      refine ((iteratedFDeriv ℝ d G (q0 + s • h) - iteratedFDeriv ℝ d G q0).le_opNorm _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have := hL _ (hmem s hs)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1] at this
      calc _ ≤ L * (s * ‖h‖) * ‖h‖ ^ d := by gcongr
        _ = _ := by ring)
  simpa using ht

@[tmio T, powerlib_foundation] private theorem prod_mix (j d : ℕ) (a b : ℝ) :
    ∏ l : Fin (j + d), (if (l : ℕ) < d then a else b) = a ^ d * b ^ j := by
  rw [Fin.prod_univ_eq_prod_range (fun l => if l < d then a else b), add_comm,
    Finset.prod_range_add]
  congr 1
  · rw [Finset.prod_congr rfl (g := fun _ => a) fun x hx => by simp [Finset.mem_range.1 hx],
      Finset.prod_const, Finset.card_range]
  · rw [Finset.prod_congr rfl (g := fun _ => b) fun x _ => by simp, Finset.prod_const,
      Finset.card_range]

open scoped Nat in
/-- **The split Taylor bound, any order.** For `h = h₁ + h₂` with `h₂` counted twice (orders
`ε`, `ε²`): if `G, …, D^{max(m,N)−1}G` are differentiable on the ball `‖q − q₀‖ ≤ r`, `DᵐG` is
`L'`-Lipschitz there and `D^{j+(N−2j)}G` is `L_j`-Lipschitz at `q₀` (`j ≤ m`), then for
`‖h₁‖ + ‖h₂‖ ≤ r`
`‖G(q₀ + h₁ + h₂) − ∑_{j ≤ m} ∑_{i ≤ N−2j} D^{j+i}G(q₀)[h₁ⁱ, h₂ʲ]/(j! i!)‖ ≤
L'‖h₂‖^{m+1} + ∑_{j ≤ m} L_j ‖h₁‖^{N−2j+1}‖h₂‖ʲ/j!` (the arguments `h₁` come first; `taylor_lip`
at `q₀ + h₁` in the direction `h₂`, and `taylor_line` for `s ↦ DʲG(q₀ + s h₁)[h₂ʲ]`). -/
@[tmio T, powerlib_foundation] theorem taylor_split_lip {G : P → V} {q0 : P} {r L' : ℝ}
    {L : ℕ → ℝ} {m N : ℕ}
    (hd : ∀ k < max m N, ∀ q ∈ closedBall q0 r, DifferentiableAt ℝ (iteratedFDeriv ℝ k G) q)
    (hl : ∀ q ∈ closedBall q0 r, ∀ q' ∈ closedBall q0 r,
      ‖iteratedFDeriv ℝ m G q - iteratedFDeriv ℝ m G q'‖ ≤ L' * ‖q - q'‖)
    (hlj : ∀ j ≤ m, ∀ q ∈ closedBall q0 r, ‖iteratedFDeriv ℝ (j + (N - 2 * j)) G q -
      iteratedFDeriv ℝ (j + (N - 2 * j)) G q0‖ ≤ L j * ‖q - q0‖)
    {h₁ h₂ : P} (hh : ‖h₁‖ + ‖h₂‖ ≤ r) :
    ‖G (q0 + h₁ + h₂) - ∑ j ∈ Finset.range (m + 1), (j ! : ℝ)⁻¹ •
        ∑ i ∈ Finset.range (N - 2 * j + 1), (i ! : ℝ)⁻¹ •
          iteratedFDeriv ℝ (j + i) G q0 (fun l => if (l : ℕ) < i then h₁ else h₂)‖ ≤
      L' * ‖h₂‖ ^ (m + 1) + ∑ j ∈ Finset.range (m + 1),
        (j ! : ℝ)⁻¹ * (L j * ‖h₁‖ ^ (N - 2 * j + 1) * ‖h₂‖ ^ j) := by
  have h20 := norm_nonneg h₂
  have hsub : closedBall (q0 + h₁) ‖h₂‖ ⊆ closedBall q0 r := by
    intro q hq
    rw [mem_closedBall, dist_eq_norm] at hq ⊢
    have : ‖q - q0‖ ≤ ‖q - (q0 + h₁)‖ + ‖h₁‖ := by
      have := norm_add_le (q - (q0 + h₁)) h₁
      rwa [show q - (q0 + h₁) + h₁ = q - q0 by abel] at this
    linarith
  have hq1 : q0 + h₁ ∈ closedBall q0 r := hsub (mem_closedBall_self h20)
  -- the expansion at `q₀ + h₁` in the direction `h₂`
  have ha := taylor_lip (G := G) (q0 := q0 + h₁) (r := ‖h₂‖) (L := L') (d := m)
    (fun k hk q hq => hd k (lt_max_of_lt_left hk) q (hsub hq))
    (fun q hq => hl q (hsub hq) _ hq1) (h := h₂) le_rfl
  -- the expansions at `q₀` in the direction `h₁` of its coefficients
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, q0 + s • h₁ ∈ closedBall q0 r := fun s hs => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    nlinarith [hs.2, norm_nonneg h₁]
  have hb : ∀ j ≤ m, ‖iteratedFDeriv ℝ j G (q0 + h₁) (fun _ => h₂) -
      ∑ i ∈ Finset.range (N - 2 * j + 1), (i ! : ℝ)⁻¹ •
        iteratedFDeriv ℝ (j + i) G q0 (fun l => if (l : ℕ) < i then h₁ else h₂)‖ ≤
      L j * ‖h₁‖ ^ (N - 2 * j + 1) * ‖h₂‖ ^ j := by
    intro j hj
    have hc : ∀ i, (Fin.cons h₁ fun l : Fin (j + i) => if (l : ℕ) < i then h₁ else h₂) =
        fun l : Fin (j + (i + 1)) => if (l : ℕ) < i + 1 then h₁ else h₂ := fun i => by
      funext l; refine Fin.cases ?_ (fun l => ?_) l <;> simp
    have ht := taylor_line
      (f := fun i s => iteratedFDeriv ℝ (j + i) G (q0 + s • h₁)
        (fun l => if (l : ℕ) < i then h₁ else h₂)) (d := N - 2 * j)
      (M := L j * ‖h₁‖ ^ (N - 2 * j + 1) * ‖h₂‖ ^ j) (fun i hi s hs => by
        convert hasDerivAt_iteratedFDeriv_line
          (hd (j + i) (lt_max_of_lt_right (by omega)) _ (hmem s hs)) _ using 2
        exact (hc i).symm)
      (fun s hs => by
        simp only [zero_smul, add_zero]
        refine ((iteratedFDeriv ℝ (j + (N - 2 * j)) G (q0 + s • h₁) -
          iteratedFDeriv ℝ (j + (N - 2 * j)) G q0).le_opNorm _).trans ?_
        have hp : ∏ l : Fin (j + (N - 2 * j)), ‖if (l : ℕ) < N - 2 * j then h₁ else h₂‖ =
            ‖h₁‖ ^ (N - 2 * j) * ‖h₂‖ ^ j := by
          rw [← prod_mix]
          exact Finset.prod_congr rfl fun l _ => by split_ifs <;> rfl
        rw [hp]
        have := hlj j hj _ (hmem s hs)
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1] at this
        calc _ ≤ L j * (s * ‖h₁‖) * (‖h₁‖ ^ (N - 2 * j) * ‖h₂‖ ^ j) := by gcongr
          _ = _ := by ring)
    have e : (fun l : Fin (j + 0) => if (l : ℕ) < 0 then h₁ else h₂) = fun _ => h₂ := by
      funext l; simp
    simpa [e] using ht
  have e : G (q0 + h₁ + h₂) - ∑ j ∈ Finset.range (m + 1), (j ! : ℝ)⁻¹ •
        ∑ i ∈ Finset.range (N - 2 * j + 1), (i ! : ℝ)⁻¹ •
          iteratedFDeriv ℝ (j + i) G q0 (fun l => if (l : ℕ) < i then h₁ else h₂) =
      (G (q0 + h₁ + h₂) - ∑ j ∈ Finset.range (m + 1), (j ! : ℝ)⁻¹ •
        iteratedFDeriv ℝ j G (q0 + h₁) (fun _ => h₂)) +
      ∑ j ∈ Finset.range (m + 1), (j ! : ℝ)⁻¹ • (iteratedFDeriv ℝ j G (q0 + h₁) (fun _ => h₂) -
        ∑ i ∈ Finset.range (N - 2 * j + 1), (i ! : ℝ)⁻¹ •
          iteratedFDeriv ℝ (j + i) G q0 (fun l => if (l : ℕ) < i then h₁ else h₂)) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ha ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j hj => ?_)))
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hb j (by simpa [Nat.lt_succ_iff] using hj)) (by positivity)

/-- A `C^{N+1}` map has, on a closed ball, differentiable and Lipschitz derivatives `DᵏG`,
`k ≤ N`, with one constant. -/
@[tmio T, powerlib_foundation] private theorem exists_iteratedFDeriv_ball {G : P → V} {q0 : P}
    {N : ℕ} (hG : ContDiffAt ℝ (N + 1) G q0) :
    ∃ r K, 0 < r ∧ 0 ≤ K ∧
      (∀ k ≤ N, ∀ q ∈ closedBall q0 r, DifferentiableAt ℝ (iteratedFDeriv ℝ k G) q) ∧
      ∀ k ≤ N, ∀ q ∈ closedBall q0 r, ∀ q' ∈ closedBall q0 r,
        ‖iteratedFDeriv ℝ k G q - iteratedFDeriv ℝ k G q'‖ ≤ K * ‖q - q'‖ := by
  have hl : ∀ k, ∃ K : NNReal, ∃ t ∈ 𝓝 q0, k ≤ N →
      LipschitzOnWith K (iteratedFDeriv ℝ k G) t := fun k => by
    by_cases hk : k ≤ N
    · obtain ⟨K, t, ht, hK⟩ := (hG.iteratedFDeriv_right (m := 1) (i := k)
        (by norm_cast; omega)).exists_lipschitzOnWith
      exact ⟨K, t, ht, fun _ => hK⟩
    · exact ⟨0, univ, univ_mem, fun h => absurd h hk⟩
  choose K t ht hK using hl
  have hev : ∀ᶠ q in 𝓝 q0, (∀ k ∈ Finset.range (N + 1), q ∈ t k) ∧ ContDiffAt ℝ (N + 1) G q :=
    ((Finset.eventually_all _).2 fun k _ => ht k).and (hG.eventually (by simp))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hev
  have hsub : closedBall q0 (δ / 2) ⊆ ball q0 δ := closedBall_subset_ball (by linarith)
  refine ⟨δ / 2, ∑ k ∈ Finset.range (N + 1), (K k : ℝ), by positivity, by positivity,
    fun k hk q hq => ?_, fun k hk q hq q' hq' => ?_⟩
  · exact (hball (hsub hq)).2.differentiableAt_iteratedFDeriv (by norm_cast; omega)
  · have hk' : k ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
    have := (hK k hk).dist_le_mul q ((hball (hsub hq)).1 k hk') q' ((hball (hsub hq')).1 k hk')
    rw [dist_eq_norm, dist_eq_norm] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact Finset.single_le_sum (f := fun k => (K k : ℝ)) (fun _ _ => NNReal.coe_nonneg _) hk'

open scoped Nat in
/-- **The Taylor bound of a `C^{d+1}` map**: `taylor_lip` on a ball where `DᵈG` is Lipschitz. -/
@[tmio T, powerlib_foundation] theorem exists_taylor_ball {G : P → V} {q0 : P} {d : ℕ}
    (hG : ContDiffAt ℝ (d + 1) G q0) :
    ∃ r L, 0 < r ∧ 0 ≤ L ∧ ∀ h : P, ‖h‖ ≤ r →
      ‖G (q0 + h) - ∑ k ∈ Finset.range (d + 1), (k ! : ℝ)⁻¹ •
        iteratedFDeriv ℝ k G q0 (fun _ => h)‖ ≤ L * ‖h‖ ^ (d + 1) := by
  obtain ⟨r, K, hr, hK, hd, hl⟩ := exists_iteratedFDeriv_ball hG
  exact ⟨r, K, hr, hK, fun h hh => taylor_lip (fun k hk => hd k hk.le)
    (fun q hq => hl d le_rfl q hq q0 (mem_closedBall_self hr.le)) hh⟩

open scoped Nat in
/-- **The split Taylor bound of a `C^{N+1}` map** (`m ≤ N`): `taylor_split_lip` on a ball where
`DᵏG` is Lipschitz for `k ≤ N`, with one constant. -/
@[tmio T, powerlib_foundation] theorem exists_split_ball {G : P → V} {q0 : P} {m N : ℕ}
    (hmN : m ≤ N) (hG : ContDiffAt ℝ (N + 1) G q0) :
    ∃ r L, 0 < r ∧ 0 ≤ L ∧ ∀ h₁ h₂ : P, ‖h₁‖ + ‖h₂‖ ≤ r →
      ‖G (q0 + h₁ + h₂) - ∑ j ∈ Finset.range (m + 1), (j ! : ℝ)⁻¹ •
          ∑ i ∈ Finset.range (N - 2 * j + 1), (i ! : ℝ)⁻¹ •
            iteratedFDeriv ℝ (j + i) G q0 (fun l => if (l : ℕ) < i then h₁ else h₂)‖ ≤
        L * (‖h₂‖ ^ (m + 1) +
          ∑ j ∈ Finset.range (m + 1), ‖h₁‖ ^ (N - 2 * j + 1) * ‖h₂‖ ^ j) := by
  obtain ⟨r, K, hr, hK, hd, hl⟩ := exists_iteratedFDeriv_ball hG
  refine ⟨r, K, hr, hK, fun h₁ h₂ hh => ?_⟩
  refine (taylor_split_lip (L := fun _ => K) (fun k hk => hd k (by omega)) (hl m hmN)
    (fun j _ q hq => hl _ (by omega) q hq q0 (mem_closedBall_self hr.le)) hh).trans ?_
  rw [mul_add, Finset.mul_sum]
  refine add_le_add_right (Finset.sum_le_sum fun j _ => ?_) _
  calc _ ≤ 1 * (K * ‖h₁‖ ^ (N - 2 * j + 1) * ‖h₂‖ ^ j) :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by exact_mod_cast j.factorial_pos))
          (by positivity)
    _ = _ := by ring

end Lipschitz

/-! ### The smooth forced system with the drive `w₀ + ε d(t)` -/

section Smooth

variable {X W : Type*} [Fintype X] [DecidableEq X] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The partial Jacobian `∂ₓF(q)` of `F : ℝ^X × W → ℝ^X`. -/
def jacX (F : (X → ℝ) × W → X → ℝ) (q : (X → ℝ) × W) : (X → ℝ) →L[ℝ] (X → ℝ) :=
  (fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ (X → ℝ) W)

/-- Its matrix. -/
def matX (F : (X → ℝ) × W → X → ℝ) (q : (X → ℝ) × W) : Matrix X X ℝ :=
  LinearMap.toMatrix' (jacX F q : (X → ℝ) →ₗ[ℝ] (X → ℝ))

@[tmio T, powerlib_foundation] theorem matX_mulVec (F : (X → ℝ) × W → X → ℝ)
    (q : (X → ℝ) × W) (v : X → ℝ) : matX F q *ᵥ v = fderiv ℝ F q (v, 0) := by
  rw [matX, LinearMap.toMatrix'_mulVec]; rfl

/-- The second derivative `D_x(∂ₓF)(q₀) y` as a linear map into matrices. -/
def smDx (F : (X → ℝ) × W → X → ℝ) (q0 : (X → ℝ) × W) : (X → ℝ) →ₗ[ℝ] Matrix X X ℝ where
  toFun y := LinearMap.toMatrix'
    ((fderiv ℝ (jacX F) q0 (y, 0) : (X → ℝ) →L[ℝ] (X → ℝ)) : (X → ℝ) →ₗ[ℝ] (X → ℝ))
  map_add' y z := by
    rw [show ((y + z, (0 : W)) : (X → ℝ) × W) = (y, 0) + (z, 0) by simp, map_add,
      ContinuousLinearMap.toLinearMap_add, map_add]
  map_smul' c y := by
    rw [show ((c • y, (0 : W)) : (X → ℝ) × W) = c • (y, 0) by simp, map_smul,
      ContinuousLinearMap.toLinearMap_smul, map_smul]; rfl

/-- The mixed second derivative `D_w(∂ₓF)(q₀) a` as a linear map into matrices. -/
def smMwV (F : (X → ℝ) × W → X → ℝ) (q0 : (X → ℝ) × W) : W →ₗ[ℝ] Matrix X X ℝ where
  toFun a := LinearMap.toMatrix'
    ((fderiv ℝ (jacX F) q0 (0, a) : (X → ℝ) →L[ℝ] (X → ℝ)) : (X → ℝ) →ₗ[ℝ] (X → ℝ))
  map_add' a b := by
    rw [show (((0 : X → ℝ), a + b) : (X → ℝ) × W) = (0, a) + (0, b) by simp, map_add,
      ContinuousLinearMap.toLinearMap_add, map_add]
  map_smul' c a := by
    rw [show (((0 : X → ℝ), c • a) : (X → ℝ) × W) = c • (0, a) by simp, map_smul,
      ContinuousLinearMap.toLinearMap_smul, map_smul]; rfl

omit [DecidableEq X] [NormedSpace ℝ W] in
@[tmio T, powerlib_foundation] theorem norm_prod_zero (y : X → ℝ) :
    ‖((y, (0 : W)) : (X → ℝ) × W)‖ = ‖y‖ := by
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]

@[tmio T, powerlib_foundation] theorem continuous_toMatrix :
    Continuous fun L : (X → ℝ) →L[ℝ] (X → ℝ) =>
      LinearMap.toMatrix' (L : (X → ℝ) →ₗ[ℝ] (X → ℝ)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
  exact (continuous_apply i).comp
    (ContinuousLinearMap.apply ℝ (X → ℝ) (Pi.single j 1)).continuous

/-- The forcing `b(t) = ∂_wF(q₀) d(t)`. -/
def smBV (F : (X → ℝ) × W → X → ℝ) (q0 : (X → ℝ) × W) (d : ℝ → W) (t : ℝ) : X → ℝ :=
  fderiv ℝ F q0 (0, d t)

/-- The nonlinear remainder of `y ↦ F(x₀ + y, w₀ + ε d(t)) + ε A₀' y`. -/
def smNV (F : (X → ℝ) × W → X → ℝ) (q0 : (X → ℝ) × W) (d : ℝ → W) (A0' : Matrix X X ℝ)
    (ε t : ℝ) (y : X → ℝ) : X → ℝ :=
  F (q0.1 + y, q0.2 + ε • d t) + ε • (A0' *ᵥ y) - matX F q0 *ᵥ y - ε • smBV F q0 d t

/-- The variational matrix `∂ₓF(x₀ + y, w₀ + ε d(t)) + ε A₀'`. -/
def smJV (F : (X → ℝ) × W → X → ℝ) (q0 : (X → ℝ) × W) (d : ℝ → W) (A0' : Matrix X X ℝ)
    (ε t : ℝ) (y : X → ℝ) : Matrix X X ℝ :=
  matX F (q0.1 + y, q0.2 + ε • d t) + ε • A0'

/-- `D_u(t) = A₀' + D_w(∂ₓF)(q₀) d(t)`. -/
def smDuV (F : (X → ℝ) × W → X → ℝ) (q0 : (X → ℝ) × W) (d : ℝ → W) (A0' : Matrix X X ℝ)
    (t : ℝ) : Matrix X X ℝ :=
  A0' + smMwV F q0 (d t)

@[tmio T, powerlib_foundation] theorem smNV_rhs (F : (X → ℝ) × W → X → ℝ)
    (q0 : (X → ℝ) × W) (d : ℝ → W) (A0' : Matrix X X ℝ) (ε t : ℝ) (y : X → ℝ) :
    matX F q0 *ᵥ y + (ε • smBV F q0 d t + smNV F q0 d A0' ε t y) =
      F (q0.1 + y, q0.2 + ε • d t) + ε • (A0' *ᵥ y) := by
  simp only [smNV]; abel

set_option maxHeartbeats 400000 in
/-- The estimates of `smooth_estimates_vec` from Lipschitz derivatives on two balls, with
constants `K = L₁(1 + a) + max M_A 0 + L₁a²`, `ρ = min r₁ r₂ / 3`, `ε₀ = min r₁ r₂ / (3(a + 1))`,
`K_J = L₂(1 + a²)`, `K_D = max D_B 0` built from the data. -/
@[tmio T, powerlib_foundation] private theorem smooth_estimates_core
    {F : (X → ℝ) × W → X → ℝ} {q0 : (X → ℝ) × W} {A0' : Matrix X X ℝ}
    {r1 L1 r2 L2 : ℝ} (hr1 : 0 < r1) (hL1 : 0 ≤ L1)
    (hd1 : ∀ q ∈ closedBall q0 r1, HasFDerivAt F (fderiv ℝ F q) q)
    (hl1 : ∀ q ∈ closedBall q0 r1, ∀ q' ∈ closedBall q0 r1,
      ‖fderiv ℝ F q - fderiv ℝ F q'‖ ≤ L1 * ‖q - q'‖) (hr2 : 0 < r2) (hL2 : 0 ≤ L2)
    (hd2 : ∀ q ∈ closedBall q0 r2, HasFDerivAt (jacX F) (fderiv ℝ (jacX F) q) q)
    (hl2 : ∀ q ∈ closedBall q0 r2, ∀ q' ∈ closedBall q0 r2,
      ‖fderiv ℝ (jacX F) q - fderiv ℝ (jacX F) q'‖ ≤ L2 * ‖q - q'‖)
    (hF0 : F q0 = 0) {d : ℝ → W} (hd : Continuous d) {a : ℝ} (hda : ∀ t, ‖d t‖ ≤ a)
    (ha0 : 0 ≤ a) {MA DB : ℝ} (hMA : ‖A0'‖ ≤ MA) (hDB : ‖fderiv ℝ (jacX F) q0‖ ≤ DB) :
    (∀ ε, 0 ≤ ε → ε ≤ min r1 r2 / (3 * (a + 1)) → ContinuousOn
      (fun p : ℝ × (X → ℝ) => smNV F q0 d A0' ε p.1 p.2)
        (Set.univ ×ˢ closedBall 0 (min r1 r2 / 3))) ∧
    (∀ ε, 0 ≤ ε → ε ≤ min r1 r2 / (3 * (a + 1)) → ∀ t,
      ‖smNV F q0 d A0' ε t 0‖ ≤ (L1 * (1 + a) + max MA 0 + L1 * a ^ 2) * ε ^ 2) ∧
    (∀ ε, 0 ≤ ε → ε ≤ min r1 r2 / (3 * (a + 1)) → ∀ t y1 y2, ‖y1‖ ≤ min r1 r2 / 3 →
      ‖y2‖ ≤ min r1 r2 / 3 → ‖smNV F q0 d A0' ε t y1 - smNV F q0 d A0' ε t y2‖ ≤
        (L1 * (1 + a) + max MA 0 + L1 * a ^ 2) * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖) ∧
    (∀ v, ‖smDx F q0 v‖ ≤ max DB 0 * ‖v‖) ∧
    (∀ ε, 0 ≤ ε → ε ≤ min r1 r2 / (3 * (a + 1)) → ContinuousOn
      (fun p : ℝ × (X → ℝ) => smJV F q0 d A0' ε p.1 p.2)
        (Set.univ ×ˢ closedBall 0 (min r1 r2 / 3))) ∧
    ∀ ε, 0 ≤ ε → ε ≤ min r1 r2 / (3 * (a + 1)) → ∀ t y, ‖y‖ ≤ min r1 r2 / 3 →
      ‖smJV F q0 d A0' ε t y - matX F q0 - smDx F q0 y - ε • smDuV F q0 d A0' t‖ ≤
        L2 * (1 + a ^ 2) * (‖y‖ ^ 2 + ε ^ 2) := by
  -- first-order Taylor bounds on the balls (mean value inequality)
  have hT1 : ∀ m ≤ r1, ∀ q1 ∈ closedBall q0 m, ∀ q2 ∈ closedBall q0 m,
      ‖F q1 - F q2 - fderiv ℝ F q0 (q1 - q2)‖ ≤ L1 * m * ‖q1 - q2‖ := fun m hm q1 h1 q2 h2 =>
    (convex_closedBall q0 m).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun q hq => (hd1 q (closedBall_subset_closedBall hm hq)).hasFDerivWithinAt)
      (fun q hq => (hl1 q (closedBall_subset_closedBall hm hq) q0 (mem_closedBall_self
        hr1.le)).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hq) hL1)) h2 h1
  have hT2 : ∀ m ≤ r2, ∀ q1 ∈ closedBall q0 m,
      ‖jacX F q1 - jacX F q0 - fderiv ℝ (jacX F) q0 (q1 - q0)‖ ≤ L2 * m * ‖q1 - q0‖ :=
    fun m hm q1 h1 => (convex_closedBall q0 m).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun q hq => (hd2 q (closedBall_subset_closedBall hm hq)).hasFDerivWithinAt)
      (fun q hq => (hl2 q (closedBall_subset_closedBall hm hq) q0 (mem_closedBall_self
        hr2.le)).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hq) hL2))
      (mem_closedBall_self ((norm_nonneg _).trans (mem_closedBall_iff_norm.1 h1))) h1
  set r := min r1 r2 with hr
  have hr0 : 0 < r := lt_min hr1 hr2
  set D2 := fderiv ℝ (jacX F) q0 with hD2
  set qp : ℝ → ℝ → (X → ℝ) → (X → ℝ) × W :=
    fun ε t y => (q0.1 + y, q0.2 + ε • d t) with hqp
  have hqd : ∀ ε t y, qp ε t y - q0 = (y, ε • d t) := by
    intro ε t y; ext <;> simp [hqp]
  have hqn : ∀ ε t y, 0 ≤ ε → ‖qp ε t y - q0‖ ≤ max ‖y‖ (ε * a) := by
    intro ε t y hε
    rw [hqd, Prod.norm_def, norm_smul, Real.norm_of_nonneg hε]
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_left (hda t) hε)
  have hεa : ∀ ε, 0 ≤ ε → ε ≤ r / (3 * (a + 1)) → ε * a ≤ r / 3 := by
    intro ε hε h
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hr13 : r / 3 ≤ r1 := (div_le_self hr0.le (by norm_num)).trans (min_le_left _ _)
  have hr23 : r / 3 ≤ r2 := (div_le_self hr0.le (by norm_num)).trans (min_le_right _ _)
  have hc : ∀ ε, Continuous (fun p : ℝ × (X → ℝ) => qp ε p.1 p.2) := fun ε => by
    simp only [hqp]
    exact (continuous_const.add continuous_snd).prodMk
      (continuous_const.add ((hd.comp continuous_fst).const_smul ε))
  have hmap : ∀ ε, 0 ≤ ε → ε ≤ r / (3 * (a + 1)) → ∀ ρ', r / 3 ≤ ρ' →
      MapsTo (fun p : ℝ × (X → ℝ) => qp ε p.1 p.2) (Set.univ ×ˢ closedBall 0 (r / 3))
        (closedBall q0 ρ') := by
    rintro ε hε hεe ρ' hρ' ⟨t, y⟩ ⟨-, hy⟩
    rw [mem_closedBall_iff_norm]
    refine (hqn ε t y hε).trans (max_le ?_ ((hεa ε hε hεe).trans hρ'))
    exact (mem_closedBall_zero_iff.1 hy).trans hρ'
  have hsq : ∀ ε t y, 0 ≤ ε →
      ‖qp ε t y - q0‖ * ‖qp ε t y - q0‖ ≤ (1 + a ^ 2) * (‖y‖ ^ 2 + ε ^ 2) := by
    intro ε t y hε
    have h := hqn ε t y hε
    have h0 := norm_nonneg (qp ε t y - q0)
    have hm : ‖qp ε t y - q0‖ * ‖qp ε t y - q0‖ ≤ ‖y‖ ^ 2 + (ε * a) ^ 2 := by
      rcases le_total ‖y‖ (ε * a) with h1 | h1
      · rw [max_eq_right h1] at h; nlinarith [norm_nonneg y]
      · rw [max_eq_left h1] at h; nlinarith [mul_nonneg hε ha0]
    nlinarith [sq_nonneg ε, sq_nonneg a, sq_nonneg ‖y‖, mul_nonneg (sq_nonneg a) (sq_nonneg ‖y‖)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε hε hεe
    have hFon : ContinuousOn F (closedBall q0 r1) := fun q hq =>
      (hd1 q hq).continuousAt.continuousWithinAt
    have h1 := hFon.comp (hc ε).continuousOn (hmap ε hε hεe r1 hr13)
    have h2 : Continuous fun p : ℝ × (X → ℝ) => ε • (A0' *ᵥ p.2) :=
      (continuous_const.matrix_mulVec continuous_snd).const_smul ε
    have h3 : Continuous fun p : ℝ × (X → ℝ) => matX F q0 *ᵥ p.2 :=
      continuous_const.matrix_mulVec continuous_snd
    have h4 : Continuous fun p : ℝ × (X → ℝ) => ε • smBV F q0 d p.1 :=
      ((fderiv ℝ F q0).continuous.comp (continuous_const.prodMk
        (hd.comp continuous_fst))).const_smul ε
    exact ((h1.add h2.continuousOn).sub h3.continuousOn).sub h4.continuousOn
  · intro ε hε hεe t
    have hsplit : ((0 : X → ℝ), ε • d t) = ε • ((0 : X → ℝ), d t) := by
      ext <;> simp
    have e : smNV F q0 d A0' ε t 0 =
        F (qp ε t 0) - F q0 - fderiv ℝ F q0 (qp ε t 0 - q0) := by
      rw [hqd, hF0, sub_zero, hsplit, map_smul]
      simp only [smNV, smBV, hqp, Matrix.mulVec_zero, smul_zero, add_zero, sub_zero]
    rw [e]
    have hm : ‖qp ε t 0 - q0‖ ≤ ε * a := by
      have := hqn ε t 0 hε; rwa [norm_zero, max_eq_right (by positivity)] at this
    refine (hT1 _ (hm.trans ((hεa ε hε hεe).trans hr13)) _
      (by rw [mem_closedBall_iff_norm]) _ (mem_closedBall_self (norm_nonneg _))).trans ?_
    have h0 := norm_nonneg (qp ε t 0 - q0)
    calc L1 * ‖qp ε t 0 - q0‖ * ‖qp ε t 0 - q0‖ ≤ L1 * (ε * a) * (ε * a) := by gcongr
      _ ≤ (L1 * (1 + a) + max MA 0 + L1 * a ^ 2) * ε ^ 2 := by
          nlinarith [mul_nonneg hL1 ha0, le_max_right MA 0, sq_nonneg ε,
            mul_nonneg hL1 (sq_nonneg ε)]
  · intro ε hε hεe t y1 y2 hy1 hy2
    have hq12 : qp ε t y1 - qp ε t y2 = (y1 - y2, 0) := by ext <;> simp [hqp]
    have e : smNV F q0 d A0' ε t y1 - smNV F q0 d A0' ε t y2 =
        (F (qp ε t y1) - F (qp ε t y2) - fderiv ℝ F q0 (qp ε t y1 - qp ε t y2)) +
          ε • (A0' *ᵥ (y1 - y2)) := by
      rw [hq12, ← matX_mulVec]
      simp only [smNV, hqp, Matrix.mulVec_sub, smul_sub]; abel
    rw [e, hq12]
    set m := ‖y1‖ + ‖y2‖ + ε * a with hmd
    have hm1 : ‖qp ε t y1 - q0‖ ≤ m := (hqn ε t y1 hε).trans (max_le (by
      have := norm_nonneg y2; have := mul_nonneg hε ha0; linarith) (by
      have := norm_nonneg y1; have := norm_nonneg y2; linarith))
    have hm2 : ‖qp ε t y2 - q0‖ ≤ m := (hqn ε t y2 hε).trans (max_le (by
      have := norm_nonneg y1; have := mul_nonneg hε ha0; linarith) (by
      have := norm_nonneg y1; have := norm_nonneg y2; linarith))
    have hmr : m ≤ r1 := by
      have := hεa ε hε hεe
      have : r / 3 + r / 3 + r / 3 ≤ r1 := by linarith [min_le_left r1 r2]
      linarith
    have hb := hT1 m hmr _ (by rw [mem_closedBall_iff_norm]; exact hm1) _
      (by rw [mem_closedBall_iff_norm]; exact hm2)
    rw [hq12, norm_prod_zero] at hb
    have hA : ‖ε • (A0' *ᵥ (y1 - y2))‖ ≤ ε * ‖A0'‖ * ‖y1 - y2‖ := by
      rw [norm_smul, Real.norm_of_nonneg hε, mul_assoc]
      exact mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) hε
    have hd0 := norm_nonneg (y1 - y2)
    have hn1 := norm_nonneg y1
    have hn2 := norm_nonneg y2
    calc _ ≤ L1 * m * ‖y1 - y2‖ + ε * ‖A0'‖ * ‖y1 - y2‖ :=
          (norm_add_le _ _).trans (add_le_add hb hA)
      _ ≤ (L1 * (1 + a) + max MA 0 + L1 * a ^ 2) * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖ := by
          rw [hmd]
          have hA0 := le_max_right MA 0
          have hεA : ε * ‖A0'‖ ≤ ε * max MA 0 :=
            mul_le_mul_of_nonneg_left (hMA.trans (le_max_left _ _)) hε
          have hk : L1 * (‖y1‖ + ‖y2‖ + ε * a) + ε * ‖A0'‖ ≤
              (L1 * (1 + a) + max MA 0 + L1 * a ^ 2) * (‖y1‖ + ‖y2‖ + ε) := by
            nlinarith [mul_nonneg hL1 ha0, mul_nonneg (mul_nonneg hL1 ha0) (add_nonneg hn1 hn2),
              mul_nonneg hA0 (add_nonneg hn1 hn2), mul_nonneg (mul_nonneg hL1 (sq_nonneg a))
                (add_nonneg (add_nonneg hn1 hn2) hε), mul_nonneg hL1 hε]
          nlinarith [mul_le_mul_of_nonneg_right hk hd0]
  · intro v
    show ‖LinearMap.toMatrix' ((D2 (v, 0) : (X → ℝ) →L[ℝ] (X → ℝ)) :
      (X → ℝ) →ₗ[ℝ] (X → ℝ))‖ ≤ _
    rw [Matrix.linfty_opNorm_toMatrix]
    refine (D2.le_opNorm _).trans ?_
    rw [norm_prod_zero]
    exact mul_le_mul_of_nonneg_right (hDB.trans (le_max_left _ _)) (norm_nonneg _)
  · intro ε hε hεe
    have hJon : ContinuousOn (jacX F) (closedBall q0 r2) := fun q hq =>
      (hd2 q hq).continuousAt.continuousWithinAt
    have h1 := continuous_toMatrix.comp_continuousOn
      (hJon.comp (hc ε).continuousOn (hmap ε hε hεe r2 hr23))
    exact h1.add continuousOn_const
  · intro ε hε hεe t y hy
    have hsplit : (y, ε • d t) =
        ((y, (0 : W)) : (X → ℝ) × W) + ε • ((0 : X → ℝ), d t) := by
      ext <;> simp
    have e : smJV F q0 d A0' ε t y - matX F q0 - smDx F q0 y - ε • smDuV F q0 d A0' t =
        LinearMap.toMatrix' ((jacX F (qp ε t y) - jacX F q0 - D2 (qp ε t y - q0) :
          (X → ℝ) →L[ℝ] (X → ℝ)) : (X → ℝ) →ₗ[ℝ] (X → ℝ)) := by
      rw [hqd, hsplit, map_add, map_smul]
      simp only [smJV, smDuV, smDx, smMwV, matX, hqp, LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_add,
        ContinuousLinearMap.toLinearMap_smul, map_sub, map_add, map_smul, smul_add]
      abel
    rw [e, Matrix.linfty_opNorm_toMatrix]
    have hm := (hqn ε t y hε).trans (max_le hy ((hεa ε hε hεe)))
    refine (hT2 _ (hm.trans hr23) _ (by rw [mem_closedBall_iff_norm])).trans ?_
    rw [mul_assoc]
    calc L2 * (‖qp ε t y - q0‖ * ‖qp ε t y - q0‖) ≤ L2 * ((1 + a ^ 2) * (‖y‖ ^ 2 + ε ^ 2)) :=
          mul_le_mul_of_nonneg_left (hsq ε t y hε) hL2
      _ = _ := by ring


/-- **The estimates of `forced_orbit` and `orbit_variational`, uniformly over a family of
fields.** For fields `F_p` (`p ∈ S`) with equilibria `q₀(p)` whose derivatives `∂F_p` and
`∂(∂ₓF_p)` are `L₁`- and `L₂`-Lipschitz on balls of the same radii `r₁`, `r₂` about `q₀(p)`,
a drive with `‖d(t)‖ ≤ a`, `‖A₀'(p)‖ ≤ M_A` and `‖D(∂ₓF_p)(q₀(p))‖ ≤ D_B`, the constants
`K, ρ, ε₀, K_J, K_D` of `smooth_estimates_vec` depend only on `r₁, L₁, r₂, L₂, a, M_A, D_B`. -/
@[tmio T, powerlib_foundation] theorem smooth_estimates_family {P : Type*} {S : Set P}
    {F : P → (X → ℝ) × W → X → ℝ} {q0 : P → (X → ℝ) × W} {A0' : P → Matrix X X ℝ}
    {r1 L1 r2 L2 : ℝ} (hr1 : 0 < r1) (hL1 : 0 ≤ L1)
    (hd1 : ∀ p ∈ S, ∀ q ∈ closedBall (q0 p) r1, HasFDerivAt (F p) (fderiv ℝ (F p) q) q)
    (hl1 : ∀ p ∈ S, ∀ q ∈ closedBall (q0 p) r1, ∀ q' ∈ closedBall (q0 p) r1,
      ‖fderiv ℝ (F p) q - fderiv ℝ (F p) q'‖ ≤ L1 * ‖q - q'‖) (hr2 : 0 < r2) (hL2 : 0 ≤ L2)
    (hd2 : ∀ p ∈ S, ∀ q ∈ closedBall (q0 p) r2,
      HasFDerivAt (jacX (F p)) (fderiv ℝ (jacX (F p)) q) q)
    (hl2 : ∀ p ∈ S, ∀ q ∈ closedBall (q0 p) r2, ∀ q' ∈ closedBall (q0 p) r2,
      ‖fderiv ℝ (jacX (F p)) q - fderiv ℝ (jacX (F p)) q'‖ ≤ L2 * ‖q - q'‖)
    (hF0 : ∀ p ∈ S, F p (q0 p) = 0) {d : ℝ → W} (hd : Continuous d) {a : ℝ}
    (hda : ∀ t, ‖d t‖ ≤ a) {MA DB : ℝ} (hMA : ∀ p ∈ S, ‖A0' p‖ ≤ MA)
    (hDB : ∀ p ∈ S, ‖fderiv ℝ (jacX (F p)) (q0 p)‖ ≤ DB) :
    ∃ K ρ ε0 KJ KD : ℝ, 0 ≤ K ∧ 0 < ρ ∧ 0 < ε0 ∧ 0 ≤ KJ ∧ 0 ≤ KD ∧ ∀ p ∈ S,
      (∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn
        (fun u : ℝ × (X → ℝ) => smNV (F p) (q0 p) d (A0' p) ε u.1 u.2)
        (Set.univ ×ˢ closedBall 0 ρ)) ∧
      (∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖smNV (F p) (q0 p) d (A0' p) ε t 0‖ ≤ K * ε ^ 2) ∧
      (∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
        ‖smNV (F p) (q0 p) d (A0' p) ε t y1 - smNV (F p) (q0 p) d (A0' p) ε t y2‖ ≤
          K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖) ∧
      (∀ v, ‖smDx (F p) (q0 p) v‖ ≤ KD * ‖v‖) ∧
      (∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn
        (fun u : ℝ × (X → ℝ) => smJV (F p) (q0 p) d (A0' p) ε u.1 u.2)
        (Set.univ ×ˢ closedBall 0 ρ)) ∧
      ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y, ‖y‖ ≤ ρ →
        ‖smJV (F p) (q0 p) d (A0' p) ε t y - matX (F p) (q0 p) - smDx (F p) (q0 p) y -
          ε • smDuV (F p) (q0 p) d (A0' p) t‖ ≤ KJ * (‖y‖ ^ 2 + ε ^ 2) := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (hda 0)
  have hr0 : 0 < min r1 r2 := lt_min hr1 hr2
  exact ⟨_, _, _, _, _, by positivity, by positivity, by positivity, by positivity,
    le_max_right _ _, fun p hp => smooth_estimates_core hr1 hL1 (hd1 p hp) (hl1 p hp) hr2 hL2
      (hd2 p hp) (hl2 p hp) (hF0 p hp) hd hda ha0 (hMA p hp) (hDB p hp)⟩

/-- The estimates of `forced_orbit` and `orbit_variational` for a `C³` vector field with an
equilibrium at `q₀` and a continuous drive `w₀ + ε d(t)` with `‖d(t)‖ ≤ a`. -/
@[tmio T, powerlib_foundation] theorem smooth_estimates_vec {F : (X → ℝ) × W → X → ℝ}
    {q0 : (X → ℝ) × W} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0) {d : ℝ → W}
    (hd : Continuous d) {a : ℝ} (hda : ∀ t, ‖d t‖ ≤ a) (A0' : Matrix X X ℝ) :
    ∃ K ρ ε0 KJ KD : ℝ, 0 ≤ K ∧ 0 < ρ ∧ 0 < ε0 ∧ 0 ≤ KJ ∧ 0 ≤ KD ∧
      (∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => smNV F q0 d A0' ε p.1 p.2)
        (Set.univ ×ˢ closedBall 0 ρ)) ∧
      (∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖smNV F q0 d A0' ε t 0‖ ≤ K * ε ^ 2) ∧
      (∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
        ‖smNV F q0 d A0' ε t y1 - smNV F q0 d A0' ε t y2‖ ≤
          K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖) ∧
      (∀ v, ‖smDx F q0 v‖ ≤ KD * ‖v‖) ∧
      (∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => smJV F q0 d A0' ε p.1 p.2)
        (Set.univ ×ˢ closedBall 0 ρ)) ∧
      ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y, ‖y‖ ≤ ρ →
        ‖smJV F q0 d A0' ε t y - matX F q0 - smDx F q0 y - ε • smDuV F q0 d A0' t‖ ≤
          KJ * (‖y‖ ^ 2 + ε ^ 2) := by
  have hF2 : ContDiffAt ℝ 2 F q0 := hF.of_le (by norm_num)
  have hJ2 : ContDiffAt ℝ 2 (jacX F) q0 :=
    (hF.fderiv_right (m := 2) (by norm_num)).clm_comp contDiffAt_const
  obtain ⟨r1, L1, hr1, hL1, hd1, hl1⟩ := exists_lipschitz_ball hF2
  obtain ⟨r2, L2, hr2, hL2, hd2, hl2⟩ := exists_lipschitz_ball hJ2
  obtain ⟨K, ρ, ε0, KJ, KD, hK, hρ, hε0, hKJ, hKD, h⟩ := smooth_estimates_family
    (S := (univ : Set Unit)) (F := fun _ => F) (q0 := fun _ => q0) (A0' := fun _ => A0') hr1 hL1
    (fun _ _ => hd1) (fun _ _ => hl1) hr2 hL2 (fun _ _ => hd2) (fun _ _ => hl2) (fun _ _ => hF0)
    hd hda (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  exact ⟨K, ρ, ε0, KJ, KD, hK, hρ, hε0, hKJ, hKD, h () trivial⟩

/-- The common data of a drive that acts harmonically to first order,
`∂_wF(q₀) d(t) = Re{β e^{jωt}}` and `D_w(∂ₓF)(q₀) d(t) = Re{G e^{jωt}}`: the forcing is
continuous and periodic, `y_p = Re{z e^{jωt}}` solves the linearization when `(jωI − A₀) z = β`,
and `D_x y_p + D_u = A₀' + Re{A₁ e^{jωt}}` with `A₁ = D_x(∂ₓF)(q₀) z + G`. -/
@[tmio T, powerlib_foundation] theorem smooth_link_vec (F : (X → ℝ) × W → X → ℝ)
    (q0 : (X → ℝ) × W) {d : ℝ → W} {ω : ℝ} (hω : ω ≠ 0) (hd : Continuous d)
    (hdp : ∀ t, d (t + 2 * Real.pi / ω) = d t) {β : X → ℂ} {G : Matrix X X ℂ}
    (hβ : ∀ t, fderiv ℝ F q0 (0, d t) = harm β ω t)
    (hG : ∀ t, smMwV F q0 (d t) = modReal G ω t) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = β)
    (A0' : Matrix X X ℝ) :
    Continuous (smBV F q0 d) ∧
      (∀ t, smBV F q0 d (t + 2 * Real.pi / ω) = smBV F q0 d t) ∧
      (∀ ε t y, smNV F q0 d A0' ε (t + 2 * Real.pi / ω) y = smNV F q0 d A0' ε t y) ∧
      Continuous (smDuV F q0 d A0') ∧
      (∀ t, harm z ω (t + 2 * Real.pi / ω) = harm z ω t) ∧
      (∀ t, HasDerivAt (harm z ω) (matX F q0 *ᵥ harm z ω t + smBV F q0 d t) t) ∧
      ∀ t, smDx F q0 (harm z ω t) + smDuV F q0 d A0' t =
        A0' + modReal (DxC (smDx F q0) z + G) ω t := by
  refine ⟨(fderiv ℝ F q0).continuous.comp (continuous_const.prodMk hd),
    fun t => by simp only [smBV, hdp], fun ε t y => by simp only [smNV, smBV, hdp],
    continuous_const.add (continuous_toMatrix.comp ((fderiv ℝ (jacX F) q0).continuous.comp
      (continuous_const.prodMk hd))), fun t => harm_periodic z hω t,
    fun t => (harm_hasDerivAt hz t).congr_deriv (by rw [smBV, hβ]), fun t => ?_⟩
  rw [Dx_harm, smDuV, hG, modReal_add]; abel

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- End-to-end for a `C³` vector field, stability. `F(x₀, w₀) = 0`, drive `w₀ + ε d(t)` acting
harmonically at `2Ω` to first order (`∂_wF d = Re{β e^{2jΩt}}`, `D_w(∂ₓF) d = Re{G e^{2jΩt}}`),
state matrix perturbation `ε A₀'`; `∂ₓF(q₀)` has the pair `±jΩ` with eigenvectors `r`, `u` and
real modal coordinates `P`, `Q` with critical columns `r`, rows `u` and a stable block of
one-period spectral radius below one (`hmod`: from `BlockAveraging.modal_of_basis`,
`BlockAveraging.stable_modal_three`, `stable_modal_of_eig` or `stable_modal_of_hurwitz`); `z` the
first-order forced response `(2jΩI − A₀) z = β`. If `Re λ₁ < 0` and `|g/2| < |λ₁|`
(`λ₁ = u A₀' r`, `g = u A₁ r̄`, `A₁ = D_x(∂ₓF) z + G`), then for all small `ε > 0` the forced
orbit exists (unique in the ball of radius `cε`) and every Floquet multiplier of its variational
equation lies inside the unit circle. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_floquet_stable_vec
    {F : (X → ℝ) × W → X → ℝ} {q0 : (X → ℝ) × W} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0)
    {Ω : ℝ} (hΩ : 0 < Ω) {d : ℝ → W} (hd : Continuous d)
    (hdp : ∀ t, d (t + 2 * Real.pi / (2 * Ω)) = d t) {β : X → ℂ} {G : Matrix X X ℂ}
    (hβ : ∀ t, fderiv ℝ F q0 (0, d t) = harm β (2 * Ω) t)
    (hG : ∀ t, smMwV F q0 (d t) = modReal G (2 * Ω) t) {r u : X → ℂ}
    (hmod : ∃ (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧ Q * matX F q0 * P = fromBlocks (complexSymm 0 Ω) 0 0 As ∧
      physLeft Q = u ∧ physRight P = r ∧
      spectralRadius ℂ ((expS As (2 * Real.pi / (2 * Ω))).map (algebraMap ℝ ℂ)) < 1)
    {z : X → ℂ} (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = β)
    (A0' : Matrix X X ℝ)
    (hs : (u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)).re < 0)
    (hg : ‖u ⬝ᵥ ((DxC (smDx F q0) z + G) *ᵥ star r) / 2‖ ^ 2 <
      ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) →
        ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
          (Periodic.monodromy (fun t => smJV F q0 d A0' ε t (y t))
            (2 * Real.pi / (2 * Ω)) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  obtain ⟨P, Q, As, hPQ, hQP, hA0, rfl, rfl, hsr⟩ := hmod
  obtain ⟨a, ha⟩ := Periodic.exists_bound_of_periodic hd hdp (by positivity)
  obtain ⟨K, ρ, ε0, KJ, KD, hK, hρ, hε0, hKJ, hKD, hNc, hN0, hNL, hDx, hJc, hJ⟩ :=
    smooth_estimates_vec hF hF0 hd ha A0'
  obtain ⟨hb, hbp, hNp, hDu, hpp, hpd, hlink⟩ :=
    smooth_link_vec F q0 (by positivity) hd hdp hβ hG hz A0'
  have h := orbit_floquet_stable hb hbp hK hρ hε0 hNc hNp hN0 hNL hKJ hKD hDx hDu hJc hJ hpp
    hpd (by positivity) rfl hPQ hQP As (by rw [hA0, mul_div_cancel_left₀ _ two_ne_zero]) hsr A0' _
    hlink hs hg
  simp only [smNV_rhs] at h
  exact h

/-- End-to-end for a `C³` vector field, parametric instability: `|λ₁| < |g/2|`. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_floquet_unstable_vec
    {F : (X → ℝ) × W → X → ℝ} {q0 : (X → ℝ) × W} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0)
    {Ω : ℝ} (hΩ : 0 < Ω) {d : ℝ → W} (hd : Continuous d)
    (hdp : ∀ t, d (t + 2 * Real.pi / (2 * Ω)) = d t) {β : X → ℂ} {G : Matrix X X ℂ}
    (hβ : ∀ t, fderiv ℝ F q0 (0, d t) = harm β (2 * Ω) t)
    (hG : ∀ t, smMwV F q0 (d t) = modReal G (2 * Ω) t) {r u : X → ℂ}
    (hmod : ∃ (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧ Q * matX F q0 * P = fromBlocks (complexSymm 0 Ω) 0 0 As ∧
      physLeft Q = u ∧ physRight P = r ∧
      spectralRadius ℂ ((expS As (2 * Real.pi / (2 * Ω))).map (algebraMap ℝ ℂ)) < 1)
    {z : X → ℂ} (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z = β)
    (A0' : Matrix X X ℝ)
    (hg : ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2 <
      ‖u ⬝ᵥ ((DxC (smDx F q0) z + G) *ᵥ star r) / 2‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε • d t) + ε • (A0' *ᵥ y t)) t) →
        Periodic.FloquetUnstable (fun t => smJV F q0 d A0' ε t (y t))
          (2 * Real.pi / (2 * Ω)) := by
  obtain ⟨P, Q, As, hPQ, hQP, hA0, rfl, rfl, hsr⟩ := hmod
  obtain ⟨a, ha⟩ := Periodic.exists_bound_of_periodic hd hdp (by positivity)
  obtain ⟨K, ρ, ε0, KJ, KD, hK, hρ, hε0, hKJ, hKD, hNc, hN0, hNL, hDx, hJc, hJ⟩ :=
    smooth_estimates_vec hF hF0 hd ha A0'
  obtain ⟨hb, hbp, hNp, hDu, hpp, hpd, hlink⟩ :=
    smooth_link_vec F q0 (by positivity) hd hdp hβ hG hz A0'
  have h := orbit_floquet_unstable hb hbp hK hρ hε0 hNc hNp hN0 hNL hKJ hKD hDx hDu hJc hJ hpp
    hpd (by positivity) rfl hPQ hQP As (by rw [hA0, mul_div_cancel_left₀ _ two_ne_zero]) hsr A0' _
    hlink hg
  simp only [smNV_rhs] at h
  exact h

end Smooth

/-! ### A scalar input driven by `V̂ cos ωt` -/

section Scalar

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `D_w(∂ₓF)(q₀)` of a scalar-input field. -/
def smM1 (F : (X → ℝ) × ℝ → X → ℝ) (q0 : (X → ℝ) × ℝ) : Matrix X X ℝ := smMwV F q0 1

/-- The variational matrix `∂ₓF(x₀ + y, w₀ + ε V̂ cos ωt) + ε A₀'` of the cosine drive. -/
def smJ (F : (X → ℝ) × ℝ → X → ℝ) (q0 : (X → ℝ) × ℝ) (Vh ω : ℝ) (A0' : Matrix X X ℝ)
    (ε t : ℝ) (y : X → ℝ) : Matrix X X ℝ :=
  smJV F q0 (fun t => Vh * Real.cos (ω * t)) A0' ε t y

/-- The modulation `A₁ = D_x(∂ₓF)(q₀) z + V̂ D_w(∂ₓF)(q₀)` along the first-order orbit
`y_p = Re{z e^{jωt}}`. -/
def smA1 (F : (X → ℝ) × ℝ → X → ℝ) (q0 : (X → ℝ) × ℝ) (Vh : ℝ) (z : X → ℂ) : Matrix X X ℂ :=
  DxC (smDx F q0) z + (Vh : ℂ) • (smM1 F q0).map (algebraMap ℝ ℂ)

/-- **The derivative of `∂ₓF` splits into its state and input parts**: the matrix of
`D(∂ₓF)(q) h` is `D_x(∂ₓF)(q) h_x + h_w D_w(∂ₓF)(q)`. -/
@[tmio T, powerlib_foundation] theorem toMatrix_fderiv_jacX (F : (X → ℝ) × ℝ → X → ℝ)
    (q h : (X → ℝ) × ℝ) :
    LinearMap.toMatrix' ((fderiv ℝ (jacX F) q h : (X → ℝ) →L[ℝ] (X → ℝ)) :
      (X → ℝ) →ₗ[ℝ] (X → ℝ)) = smDx F q h.1 + h.2 • smM1 F q := by
  have e : h = (h.1, 0) + h.2 • ((0 : X → ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul]
  rfl

/-- The cosine drive `d(t) = V̂ cos ωt` of a scalar input is continuous, `2π/ω`-periodic and
harmonic to first order with `β = V̂ ∂_wF(q₀)` and `G = V̂ D_w(∂ₓF)(q₀)`. -/
@[tmio T, powerlib_foundation] theorem cos_drive (F : (X → ℝ) × ℝ → X → ℝ)
    (q0 : (X → ℝ) × ℝ) (Vh : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    Continuous (fun t => Vh * Real.cos (ω * t)) ∧
      (∀ t, Vh * Real.cos (ω * (t + 2 * Real.pi / ω)) = Vh * Real.cos (ω * t)) ∧
      (∀ t, fderiv ℝ F q0 (0, Vh * Real.cos (ω * t)) =
        harm ((Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ)) ω t) ∧
      ∀ t, smMwV F q0 (Vh * Real.cos (ω * t)) =
        modReal ((Vh : ℂ) • (smM1 F q0).map (algebraMap ℝ ℂ)) ω t := by
  have e : ∀ t, ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := fun t => by field_simp
  refine ⟨by fun_prop, fun t => by rw [e, Real.cos_add_two_pi], fun t => ?_, fun t => ?_⟩
  · rw [show (((0 : X → ℝ), Vh * Real.cos (ω * t)) : (X → ℝ) × ℝ) =
      (Vh * Real.cos (ω * t)) • ((0 : X → ℝ), (1 : ℝ)) by ext <;> simp, map_smul]
    funext i; simp [harm]; ring
  · rw [show Vh * Real.cos (ω * t) = (Vh * Real.cos (ω * t)) • (1 : ℝ) by simp, map_smul]
    ext i j; simp [smM1, modReal, NormalForm.pumpRe]; ring

/-- The forcing `b(t) = V̂ cos(ωt) ∂_wF(q₀)` of the cosine drive. -/
def smB (F : (X → ℝ) × ℝ → X → ℝ) (q0 : (X → ℝ) × ℝ) (Vh ω t : ℝ) : X → ℝ :=
  (Vh * Real.cos (ω * t)) • fderiv ℝ F q0 (0, 1)

/-- The nonlinear remainder `smNV` of the cosine drive. -/
def smN (F : (X → ℝ) × ℝ → X → ℝ) (q0 : (X → ℝ) × ℝ) (Vh ω : ℝ) (A0' : Matrix X X ℝ)
    (ε t : ℝ) (y : X → ℝ) : X → ℝ :=
  F (q0.1 + y, q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y) - matX F q0 *ᵥ y -
    ε • smB F q0 Vh ω t

/-- `D_u(t) = A₀' + V̂ cos(ωt) D_w(∂ₓF)(q₀)` of the cosine drive. -/
def smDu (F : (X → ℝ) × ℝ → X → ℝ) (q0 : (X → ℝ) × ℝ) (Vh ω : ℝ) (A0' : Matrix X X ℝ)
    (t : ℝ) : Matrix X X ℝ :=
  A0' + (Vh * Real.cos (ω * t)) • smM1 F q0

/-- The cosine-drive data are `smBV`, `smNV`, `smDuV` at `d(t) = V̂ cos ωt`. -/
@[tmio T, powerlib_foundation] theorem cos_drive_data (F : (X → ℝ) × ℝ → X → ℝ)
    (q0 : (X → ℝ) × ℝ) (Vh ω : ℝ) (A0' : Matrix X X ℝ) :
    smB F q0 Vh ω = smBV F q0 (fun t => Vh * Real.cos (ω * t)) ∧
      smN F q0 Vh ω A0' = smNV F q0 (fun t => Vh * Real.cos (ω * t)) A0' ∧
      smDu F q0 Vh ω A0' = smDuV F q0 (fun t => Vh * Real.cos (ω * t)) A0' := by
  have hB : smB F q0 Vh ω = smBV F q0 (fun t => Vh * Real.cos (ω * t)) := funext fun t => by
    rw [smB, smBV, show (((0 : X → ℝ), Vh * Real.cos (ω * t)) : (X → ℝ) × ℝ) =
      (Vh * Real.cos (ω * t)) • ((0 : X → ℝ), (1 : ℝ)) by ext <;> simp, map_smul]
  refine ⟨hB, funext fun ε => funext fun t => funext fun y => ?_, funext fun t => ?_⟩
  · simp only [smN, smNV, hB, smul_eq_mul]
  · rw [smDu, smDuV, smM1, show Vh * Real.cos (ω * t) = (Vh * Real.cos (ω * t)) • (1 : ℝ) by
      simp, map_smul, smul_eq_mul, mul_one]

@[tmio T, powerlib_foundation] theorem smN_rhs (F : (X → ℝ) × ℝ → X → ℝ) (q0 : (X → ℝ) × ℝ)
    (Vh ω : ℝ) (A0' : Matrix X X ℝ) (ε t : ℝ) (y : X → ℝ) :
    matX F q0 *ᵥ y + (ε • smB F q0 Vh ω t + smN F q0 Vh ω A0' ε t y) =
      F (q0.1 + y, q0.2 + ε * (Vh * Real.cos (ω * t))) + ε • (A0' *ᵥ y) := by
  obtain ⟨hB, hN, -⟩ := cos_drive_data F q0 Vh ω A0'
  rw [hB, hN]
  exact smNV_rhs F q0 _ A0' ε t y

/-- `smooth_estimates_vec` for the cosine drive `w₀ + ε V̂ cos ωt` (`‖V̂ cos ωt‖ ≤ |V̂|`). -/
@[tmio T, powerlib_foundation] theorem smooth_estimates {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0) (Vh ω : ℝ)
    (A0' : Matrix X X ℝ) :
    ∃ K ρ ε0 KJ KD : ℝ, 0 ≤ K ∧ 0 < ρ ∧ 0 < ε0 ∧ 0 ≤ KJ ∧ 0 ≤ KD ∧
      (∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => smN F q0 Vh ω A0' ε p.1 p.2)
        (Set.univ ×ˢ closedBall 0 ρ)) ∧
      (∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖smN F q0 Vh ω A0' ε t 0‖ ≤ K * ε ^ 2) ∧
      (∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
        ‖smN F q0 Vh ω A0' ε t y1 - smN F q0 Vh ω A0' ε t y2‖ ≤
          K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖) ∧
      (∀ v, ‖smDx F q0 v‖ ≤ KD * ‖v‖) ∧
      (∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => smJ F q0 Vh ω A0' ε p.1 p.2)
        (Set.univ ×ˢ closedBall 0 ρ)) ∧
      ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y, ‖y‖ ≤ ρ →
        ‖smJ F q0 Vh ω A0' ε t y - matX F q0 - smDx F q0 y - ε • smDu F q0 Vh ω A0' t‖ ≤
          KJ * (‖y‖ ^ 2 + ε ^ 2) := by
  obtain ⟨-, hN, hD⟩ := cos_drive_data F q0 Vh ω A0'
  rw [hN, hD]
  exact smooth_estimates_vec hF hF0 (by fun_prop) (a := |Vh|) (fun t => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg Vh) (Real.abs_cos_le_one _)) A0'

/-- `smooth_link_vec` for the cosine drive (`cos_drive`). -/
@[tmio T, powerlib_foundation] theorem smooth_link (F : (X → ℝ) × ℝ → X → ℝ)
    (q0 : (X → ℝ) × ℝ) {Vh ω : ℝ} (hω : ω ≠ 0) {z : X → ℂ}
    (hz : ((ω : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix X X ℝ) :
    Continuous (smB F q0 Vh ω) ∧ (∀ t, smB F q0 Vh ω (t + 2 * Real.pi / ω) = smB F q0 Vh ω t) ∧
      (∀ ε t y, smN F q0 Vh ω A0' ε (t + 2 * Real.pi / ω) y = smN F q0 Vh ω A0' ε t y) ∧
      Continuous (smDu F q0 Vh ω A0') ∧
      (∀ t, harm z ω (t + 2 * Real.pi / ω) = harm z ω t) ∧
      (∀ t, HasDerivAt (harm z ω) (matX F q0 *ᵥ harm z ω t + smB F q0 Vh ω t) t) ∧
      ∀ t, smDx F q0 (harm z ω t) + smDu F q0 Vh ω A0' t =
        A0' + modReal (smA1 F q0 Vh z) ω t := by
  obtain ⟨hB, hN, hD⟩ := cos_drive_data F q0 Vh ω A0'
  obtain ⟨hd, hdp, hβ, hG⟩ := cos_drive F q0 Vh hω
  rw [hB, hN, hD]
  exact smooth_link_vec F q0 hω hd hdp hβ hG hz A0'

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- End-to-end for a `C³` field with a scalar input driven by `V̂ cos 2Ωt`, stability:
`smooth_orbit_floquet_stable_vec` with `β = V̂ ∂_wF(q₀)`, `A₁ = smA1` (`cos_drive`). -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_floquet_stable {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0) {Vh Ω : ℝ} (hΩ : 0 < Ω)
    {r u : X → ℂ}
    (hmod : ∃ (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧ Q * matX F q0 * P = fromBlocks (complexSymm 0 Ω) 0 0 As ∧
      physLeft Q = u ∧ physRight P = r ∧
      spectralRadius ℂ ((expS As (2 * Real.pi / (2 * Ω))).map (algebraMap ℝ ℂ)) < 1)
    {z : X → ℂ}
    (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix X X ℝ)
    (hs : (u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)).re < 0)
    (hg : ‖u ⬝ᵥ (smA1 F q0 Vh z *ᵥ star r) / 2‖ ^ 2 <
      ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (2 * Ω * t))) +
            ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (2 * Ω * t))) +
            ε • (A0' *ᵥ y t)) t) →
        ∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 →
          (Periodic.monodromy (fun t => smJ F q0 Vh (2 * Ω) A0' ε t (y t))
            (2 * Real.pi / (2 * Ω)) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  obtain ⟨hd, hdp, hβ, hG⟩ := cos_drive F q0 Vh (by positivity : (2 * Ω) ≠ 0)
  exact smooth_orbit_floquet_stable_vec hF hF0 hΩ hd hdp hβ hG hmod hz A0' hs hg

/-- End-to-end for a `C³` field with a scalar input driven by `V̂ cos 2Ωt`, parametric
instability: `|λ₁| < |g/2|`. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_floquet_unstable {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 3 F q0) (hF0 : F q0 = 0) {Vh Ω : ℝ} (hΩ : 0 < Ω)
    {r u : X → ℂ}
    (hmod : ∃ (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧ Q * matX F q0 * P = fromBlocks (complexSymm 0 Ω) 0 0 As ∧
      physLeft Q = u ∧ physRight P = r ∧
      spectralRadius ℂ ((expS As (2 * Real.pi / (2 * Ω))).map (algebraMap ℝ ℂ)) < 1)
    {z : X → ℂ}
    (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX F q0).map (algebraMap ℝ ℂ) *ᵥ z =
      (Vh : ℂ) • fun i => ((fderiv ℝ F q0 (0, 1) i : ℝ) : ℂ))
    (A0' : Matrix X X ℝ)
    (hg : ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2 <
      ‖u ⬝ᵥ (smA1 F q0 Vh z *ᵥ star r) / 2‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (2 * Ω * t))) +
            ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (F (q0.1 + y t, q0.2 + ε * (Vh * Real.cos (2 * Ω * t))) +
            ε • (A0' *ᵥ y t)) t) →
        Periodic.FloquetUnstable (fun t => smJ F q0 Vh (2 * Ω) A0' ε t (y t))
          (2 * Real.pi / (2 * Ω)) := by
  obtain ⟨hd, hdp, hβ, hG⟩ := cos_drive F q0 Vh (by positivity : (2 * Ω) ≠ 0)
  exact smooth_orbit_floquet_unstable_vec hF hF0 hΩ hd hdp hβ hG hmod hz A0' hg

end Scalar

/-! ### Derivatives from directional derivatives -/

section Line

variable {X W : Type*} [Fintype X] [DecidableEq X] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The partial Jacobian from directional derivatives along `x + s y`. -/
@[tmio T, powerlib_foundation] theorem matX_of_line {F : (X → ℝ) × W → X → ℝ}
    {q : (X → ℝ) × W} (hF : DifferentiableAt ℝ F q) {M : Matrix X X ℝ}
    (h : ∀ y, HasDerivAt (fun s : ℝ => F (q.1 + s • y, q.2)) (M *ᵥ y) 0) : matX F q = M := by
  have hv : ∀ y, matX F q *ᵥ y = M *ᵥ y := fun y => by
    have hl := HasFDerivAt.hasLineDerivAt hF.hasFDerivAt ((y, 0) : (X → ℝ) × W)
    have e : ∀ s : ℝ, q + s • ((y, (0 : W)) : (X → ℝ) × W) = (q.1 + s • y, q.2) := fun s => by
      ext <;> simp
    simp only [HasLineDerivAt, e] at hl
    rw [matX_mulVec]
    exact hl.unique (h y)
  ext i j
  simpa [Matrix.mulVec_single_one] using congrFun (hv (Pi.single j 1)) i

/-- The partial Jacobian sees only the state slice: if `F(q₁ + y, q₂) = G(q₁' + y, q₂') + c` for
every `y`, with `F` and `G` differentiable at `q` and `q'`, then `∂ₓF(q) = ∂ₓG(q')`. -/
@[tmio T, powerlib_foundation] theorem matX_of_slice {W' : Type*} [NormedAddCommGroup W']
    [NormedSpace ℝ W'] {F : (X → ℝ) × W → X → ℝ} {G : (X → ℝ) × W' → X → ℝ}
    {q : (X → ℝ) × W} {q' : (X → ℝ) × W'} {c : X → ℝ} (hF : DifferentiableAt ℝ F q)
    (hG : DifferentiableAt ℝ G q') (h : ∀ y, F (q.1 + y, q.2) = G (q'.1 + y, q'.2) + c) :
    matX F q = matX G q' := by
  refine matX_of_line hF fun y => ?_
  have hl : HasDerivAt (fun s : ℝ => G (q' + s • ((y, 0) : (X → ℝ) × W'))) (matX G q' *ᵥ y)
      0 := by
    rw [matX_mulVec]; exact HasFDerivAt.hasLineDerivAt hG.hasFDerivAt _
  refine (hl.add_const c).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [h]
  congr 2
  ext <;> simp

omit [DecidableEq X] in
/-- The input derivative `∂_wF(q) a` from the directional derivative along `w + s a`. -/
@[tmio T, powerlib_foundation] theorem fderivW_of_lineV {F : (X → ℝ) × W → X → ℝ}
    {q : (X → ℝ) × W} (hF : DifferentiableAt ℝ F q) (a : W) {b : X → ℝ}
    (h : HasDerivAt (fun s : ℝ => F (q.1, q.2 + s • a)) b 0) : fderiv ℝ F q (0, a) = b := by
  have hl := HasFDerivAt.hasLineDerivAt hF.hasFDerivAt (((0 : X → ℝ), a) : (X → ℝ) × W)
  have e : ∀ s : ℝ, q + s • (((0 : X → ℝ), a) : (X → ℝ) × W) = (q.1, q.2 + s • a) := fun s => by
    ext <;> simp
  simp only [HasLineDerivAt, e] at hl
  exact hl.unique h

/-- The entries of `∂ₓF` along a line through `q₀` have the derivatives of the second
derivative `D(∂ₓF)(q₀) v`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_matX_line {F : (X → ℝ) × W → X → ℝ}
    {q0 : (X → ℝ) × W} (hF : ContDiffAt ℝ 2 F q0) (v : (X → ℝ) × W) (i j : X) :
    HasDerivAt (fun t : ℝ => matX F (q0 + t • v) i j)
      (LinearMap.toMatrix' ((fderiv ℝ (jacX F) q0 v : (X → ℝ) →L[ℝ] (X → ℝ)) :
        (X → ℝ) →ₗ[ℝ] (X → ℝ)) i j) 0 := by
  have hJ : DifferentiableAt ℝ (jacX F) q0 :=
    ((hF.fderiv_right (m := 1) (by norm_num)).clm_comp contDiffAt_const).differentiableAt
      (by norm_num)
  have h2 := (ContinuousLinearMap.apply ℝ (X → ℝ) (Pi.single j 1)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (HasFDerivAt.hasLineDerivAt hJ.hasFDerivAt v)
  simpa [matX, LinearMap.toMatrix'_apply, Function.comp_def] using hasDerivAt_pi.1 h2 i

/-- `D_x(∂ₓF)(q₀) y` from the entries of `∂ₓF` along `x₀ + t y`. -/
@[tmio T, powerlib_foundation] theorem smDx_of_line {F : (X → ℝ) × W → X → ℝ}
    {q0 : (X → ℝ) × W} (hF : ContDiffAt ℝ 2 F q0) (y : X → ℝ) {Jr : ℝ → Matrix X X ℝ}
    (hJr : ∀ᶠ t in 𝓝 (0 : ℝ), matX F (q0.1 + t • y, q0.2) = Jr t)
    {M : Matrix X X ℝ} (hM : ∀ i j, HasDerivAt (fun t => Jr t i j) (M i j) 0) :
    smDx F q0 y = M := by
  ext i j
  have h := hasDerivAt_matX_line hF ((y, (0 : W)) : (X → ℝ) × W) i j
  have e : ∀ t : ℝ, q0 + t • ((y, (0 : W)) : (X → ℝ) × W) = (q0.1 + t • y, q0.2) :=
    fun t => by ext <;> simp
  simp only [e] at h
  have h2 : HasDerivAt (fun t => Jr t i j) _ 0 := h.congr_of_eventuallyEq
    (hJr.mono fun t ht => by show Jr t i j = _; rw [← ht])
  exact h2.unique (hM i j)

/-- `D_w(∂ₓF)(q₀) a` from the entries of `∂ₓF` along `w₀ + t a`. -/
@[tmio T, powerlib_foundation] theorem smMwV_of_line {F : (X → ℝ) × W → X → ℝ}
    {q0 : (X → ℝ) × W} (hF : ContDiffAt ℝ 2 F q0) (a : W) {Jr : ℝ → Matrix X X ℝ}
    (hJr : ∀ᶠ t in 𝓝 (0 : ℝ), matX F (q0.1, q0.2 + t • a) = Jr t)
    {M : Matrix X X ℝ} (hM : ∀ i j, HasDerivAt (fun t => Jr t i j) (M i j) 0) :
    smMwV F q0 a = M := by
  ext i j
  have h := hasDerivAt_matX_line hF (((0 : X → ℝ), a) : (X → ℝ) × W) i j
  have e : ∀ t : ℝ, q0 + t • (((0 : X → ℝ), a) : (X → ℝ) × W) = (q0.1, q0.2 + t • a) :=
    fun t => by ext <;> simp
  simp only [e] at h
  have h2 : HasDerivAt (fun t => Jr t i j) _ 0 := h.congr_of_eventuallyEq
    (hJr.mono fun t ht => by show Jr t i j = _; rw [← ht])
  exact h2.unique (hM i j)

omit [DecidableEq X] in
/-- `∂_wF(q) 1` of a scalar-input field from the directional derivative along `w + s`. -/
@[tmio T, powerlib_foundation] theorem fderivW_of_line {F : (X → ℝ) × ℝ → X → ℝ}
    {q : (X → ℝ) × ℝ} (hF : DifferentiableAt ℝ F q) {b : X → ℝ}
    (h : HasDerivAt (fun s : ℝ => F (q.1, q.2 + s)) b 0) : fderiv ℝ F q (0, 1) = b :=
  fderivW_of_lineV hF 1 (by simpa using h)

/-- `D_w(∂ₓF)(q₀)` of a scalar-input field from the entries of `∂ₓF` along `w₀ + t`. -/
@[tmio T, powerlib_foundation] theorem smM1_of_line {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F q0) {Jr : ℝ → Matrix X X ℝ}
    (hJ : ∀ᶠ t in 𝓝 (0 : ℝ), matX F (q0.1, q0.2 + t) = Jr t) {M : Matrix X X ℝ}
    (hM : ∀ i j, HasDerivAt (fun t => Jr t i j) (M i j) 0) : smM1 F q0 = M :=
  smMwV_of_line hF 1 (hJ.mono fun t ht => by rwa [smul_eq_mul, mul_one]) hM

end Line

/-! ### Derivatives from complexified directional derivatives -/

section Lift

variable {X W : Type*} [Fintype X] [DecidableEq X] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The complexification of a real vector. -/
def ofv (y : X → ℝ) : X → ℂ := fun i => (y i : ℂ)

omit [Fintype X] [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem hasDerivAt_ofv {G : ℝ → X → ℝ} {G' : X → ℝ} {s : ℝ}
    (h : HasDerivAt G G' s) : HasDerivAt (fun s => ofv (G s)) (ofv G') s :=
  hasDerivAt_pi.2 fun i => (hasDerivAt_pi.1 h i).ofReal_comp

/-- The partial Jacobian from a complexified directional derivative: if the complexification of
`s ↦ F(x + s y, w)` has the derivative `M_c ȳ` for every `y`, then `∂ₓF = M_c`. -/
@[tmio T, powerlib_foundation] theorem matX_of_lift {F : (X → ℝ) × W → X → ℝ}
    {q : (X → ℝ) × W} (hF : DifferentiableAt ℝ F q) {Mc : Matrix X X ℂ}
    (h : ∀ y, HasDerivAt (fun s : ℝ => ofv (F (q.1 + s • y, q.2))) (Mc *ᵥ ofv y) 0) :
    (matX F q).map (algebraMap ℝ ℂ) = Mc := by
  ext i j
  have h1 := hasDerivAt_ofv
    (HasFDerivAt.hasLineDerivAt hF.hasFDerivAt ((Pi.single j 1, 0) : (X → ℝ) × W))
  have hs : ofv (Pi.single j (1 : ℝ)) = Pi.single j (1 : ℂ) := by
    funext k; by_cases hk : k = j
    · subst hk; simp [ofv]
    · simp [ofv, hk]
  have h2 := h (Pi.single j 1)
  rw [hs] at h2
  have e : ∀ s : ℝ, q + s • ((Pi.single j 1 : X → ℝ), (0 : W)) = (q.1 + s • Pi.single j 1, q.2) :=
    fun s => by ext <;> simp
  simp only [e] at h1
  have hu := congrFun (h1.unique h2) i
  rw [← matX_mulVec] at hu
  simpa [ofv, Matrix.mulVec_single_one] using hu

omit [DecidableEq X] in
/-- The input derivative `∂_wF` of a scalar-input field from a complexified directional
derivative. -/
@[tmio T, powerlib_foundation] theorem fderivW_of_lift {F : (X → ℝ) × ℝ → X → ℝ}
    {q : (X → ℝ) × ℝ} (hF : DifferentiableAt ℝ F q) {b : X → ℂ}
    (h : HasDerivAt (fun s : ℝ => ofv (F (q.1, q.2 + s))) b 0) :
    ofv (fderiv ℝ F q (0, 1)) = b := by
  have h1 := hasDerivAt_ofv
    (HasFDerivAt.hasLineDerivAt hF.hasFDerivAt (((0 : X → ℝ), (1 : ℝ)) : (X → ℝ) × ℝ))
  have e : ∀ s : ℝ, q + s • ((0 : X → ℝ), (1 : ℝ)) = (q.1, q.2 + s) := fun s => by ext <;> simp
  simp only [e] at h1
  exact h1.unique h

/-- `D_x(∂ₓF)(q₀) y` from complexified entries along the line `x₀ + t y`. -/
@[tmio T, powerlib_foundation] theorem smDx_of_lift {F : (X → ℝ) × W → X → ℝ}
    {q0 : (X → ℝ) × W} (hF : ContDiffAt ℝ 2 F q0) (y : X → ℝ) {Jc : ℝ → Matrix X X ℂ}
    (hJc : ∀ᶠ t in 𝓝 (0 : ℝ), (matX F (q0.1 + t • y, q0.2)).map (algebraMap ℝ ℂ) = Jc t)
    {M : Matrix X X ℂ} (hM : ∀ i j, HasDerivAt (fun t => Jc t i j) (M i j) 0) :
    (smDx F q0 y).map (algebraMap ℝ ℂ) = M := by
  ext i j
  have h := (hasDerivAt_matX_line hF ((y, (0 : W)) : (X → ℝ) × W) i j).ofReal_comp
  have e : ∀ t : ℝ, q0 + t • ((y, (0 : W)) : (X → ℝ) × W) = (q0.1 + t • y, q0.2) := fun t => by
    ext <;> simp
  simp only [e] at h
  have h2 : HasDerivAt (fun t => Jc t i j) _ 0 := h.congr_of_eventuallyEq
    (hJc.mono fun t ht => by simp only [← ht]; rfl)
  exact h2.unique (hM i j)

/-- `D_w(∂ₓF)(q₀)` of a scalar-input field from complexified entries along the line `w₀ + t`. -/
@[tmio T, powerlib_foundation] theorem smM1_of_lift {F : (X → ℝ) × ℝ → X → ℝ}
    {q0 : (X → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F q0) {Jc : ℝ → Matrix X X ℂ}
    (hJc : ∀ᶠ t in 𝓝 (0 : ℝ), (matX F (q0.1, q0.2 + t)).map (algebraMap ℝ ℂ) = Jc t)
    {M : Matrix X X ℂ} (hM : ∀ i j, HasDerivAt (fun t => Jc t i j) (M i j) 0) :
    (smM1 F q0).map (algebraMap ℝ ℂ) = M := by
  ext i j
  have h := (hasDerivAt_matX_line hF ((0 : X → ℝ), (1 : ℝ)) i j).ofReal_comp
  have e : ∀ t : ℝ, q0 + t • ((0 : X → ℝ), (1 : ℝ)) = (q0.1, q0.2 + t) := fun t => by
    ext <;> simp
  simp only [e] at h
  have h2 : HasDerivAt (fun t => Jc t i j) _ 0 := h.congr_of_eventuallyEq
    (hJc.mono fun t ht => by simp only [← ht]; rfl)
  exact h2.unique (hM i j)

omit [Fintype X] [DecidableEq X] in
/-- `D_x z` for a complex direction from the real directions: if `D(Re z)` and `D(Im z)` lift to
`M(Re z)`, `M(Im z)` with `M` complex-linear, then `D_x z = M z`. -/
@[tmio T, powerlib_foundation] theorem DxC_of_lift (Dx : (X → ℝ) →ₗ[ℝ] Matrix X X ℝ)
    (M : (X → ℂ) →ₗ[ℂ] Matrix X X ℂ) (h : ∀ y, (Dx y).map (algebraMap ℝ ℂ) = M (ofv y))
    (z : X → ℂ) : DxC Dx z = M z := by
  have hz : z = ofv (fun k => (z k).re) + I • ofv (fun k => (z k).im) := by
    funext k; apply Complex.ext <;> simp [ofv]
  have e1 := h (fun k => (z k).re)
  have e2 := h (fun k => (z k).im)
  conv_rhs => rw [hz, map_add, map_smul, ← e1, ← e2]
  ext i j
  apply Complex.ext <;> simp [DxC]

omit [DecidableEq X] in
/-- Derivatives of the entries of `A J(t) B` from those of `J(t)`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_conj_entries {J : ℝ → Matrix X X ℂ}
    {M : Matrix X X ℂ} (hM : ∀ i j, HasDerivAt (fun t => J t i j) (M i j) 0)
    (A B : Matrix X X ℂ) (i j : X) :
    HasDerivAt (fun t => (A * J t * B) i j) ((A * M * B) i j) 0 := by
  simp only [Matrix.mul_apply]
  refine HasDerivAt.fun_sum fun k _ => ?_
  refine HasDerivAt.mul_const (HasDerivAt.fun_sum fun l _ => ?_) _
  exact (hM l k).const_mul _

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem map_ofReal_mulVec_ofv (M : Matrix X X ℝ) (y : X → ℝ) :
    M.map (algebraMap ℝ ℂ) *ᵥ ofv y = ofv (M *ᵥ y) := by
  funext i; simp [ofv, Matrix.mulVec, dotProduct]

end Lift

end powerlib.ParametricResonance.ForcedOrbit
