import theorem.ParametricResonance.SecondOrderShift
import theorem.ParametricResonance.CombinationAveraging
import theorem.ParametricResonance.TongueQuadratic

/-! # Second-order averaging of a modal periodic system: the tongue tip at Floquet level

`SecondOrderShift` defines the second-order shift `s₂` of the five-types document and proves the
first near-identity transformation; its `Model boundary.` left open the step to the Floquet
multipliers. This module takes it. For `ẋ = (Λ + εM(t) + ε²N(t) + ε³R(t)) x` with
trigonometric `M`, `N` (`Data`), the periodic transformation `x = (I + εW)(I + ε²V) y` removes
every non-resonant harmonic of the first-order term and of the second-order coefficient `N₂`; in
the frame `y = e^{tΛ} z` the resonant couplings are the constants `M̂`, `N̂`, and the monodromy is
`C₀ e^{TΛ}(I + TB + (T²/2)B²) C₀⁻¹ + O(ε³)` with the slow flow `B = εM̂ + ε²N̂`. At a two-mode
cluster this decides Floquet stability with a margin of order `ε²`, in particular at the tip of
a first-order tongue, where the second-order coefficient sets the threshold.

Model boundary.
* Modal form: finite `ι`, `Λ = diag λ`, `M(t) = Σ_a e^{jf_aωt} m_a`, `N(t) = Σ_b e^{jf₂_bωt} n_b`
  with integer harmonic numbers, `ω > 0`, `T = 2π/ω` (`Data`); `R` is any remainder with
  `‖R(t)‖ ≤ C_R` on `[0, T]` (it may depend on `ε`), `X` any fundamental matrix with `X(0) = I`.
  The kept couplings are the exact resonances `ν − λ_i + λ_j = 0` (`resSet`); near resonances
  are transformed and enter the constants through large generators.
* Proved: the homological equations of both transformations (`trig_homological`,
  `hasDerivAt_W`, `hasDerivAt_V`), the exact transformed system (`transformed`), the constant
  couplings in the frame (`frame_hat`), and the monodromy bound `O(ε³)` with a constant
  independent of `ε` and `R` (`monodromy_second`). At a cluster `ι = Fin 2 ⊕ Z` with both cluster
  multipliers `e^{Tλ} = c`, `|c| = 1`: if both roots of `εS₁ + ε²S₂` (`S₁ = M̂₁₁`, `S₂ = N̂₁₁`)
  have real part `≤ −κε²` and are `sε` apart, and `|e^{Tλ_z}| < 1` on the rest, every multiplier
  has `|μ| < 1` for all small `ε` (`modal_stable2`); a root with real part `≥ κε²`, `sε` from the
  other, and `e^{Tλ_z} ≠ c` on the rest give a multiplier `|μ| > 1` (`modal_unstable2`).
* Tongue tip: for `det S₁ = 0`, `tr S₁ ≠ 0` the roots are `ε²κ₂ + O(ε³)` and `ε tr S₁ + O(ε²)`
  (`slow_roots`, `κ₂ = tipCoeff S₁ S₂`); `Re κ₂ < 0` (with `Re tr S₁ < 0`) gives stability,
  `Re κ₂ > 0` instability (`tip_stable2`, `tip_unstable2`); in `TongueQuadratic`'s variables
  (`σ = εG/2 + ε²σ₂`, `ε₁ = 2σ/G`, `χ = ε₁²c/σ`, `x = ε/ε₁`, `Re κ₂ = c − σ₂`) the sign of
  `x + χx² − 1 = ε²(c − σ₂)/σ` decides (`tip_threshold`).
* Not formalized: (i) uniformity of the `ε`-range in `σ₂`. `tip_threshold` decides every fixed
  `σ₂ ≠ c` for `ε` below a bound that depends on `σ₂`; the quantitative form "the Floquet
  threshold is `x + χx² = 1` up to `O(ε)` relative error" needs the constants of
  `monodromy_second` and `slow_roots` uniform over a compact range of `σ₂` (the data depend on
  `σ₂` through `N`); nothing is claimed at `σ₂ = c`. (ii) Two cluster roots closer than `sε`
  (a double root of the slow flow). (iii) The exponent `λ_m + ε²s₂(m) + O(ε³)` of a simple
  non-resonant mode: the eigenvalue step here is the `2 × 2` separation lemma
  `exists_eig_near_sep`; the `1 × 1` cluster `Unit ⊕ Z` is not instantiated.
  (iv) The physical system: `Data` takes the modal coefficients as given trigonometric sums. The
  passage from `BlockAveraging.physJ` (`A₀c + ε(A₀' + Re{A₁e^{jωt}}) + ε²R_ε(t)`, with
  `R_ε` split into a trigonometric `ε²` term and a bounded `ε³` remainder) to `pump` with
  `A' = L A₀' R`, `Ã = L A₁ R`, `B̃ = L Ā₁ R`, and the real-to-complex modal change, are not
  formalized here; multipliers are invariant under the constant change of coordinates.
  (v) A closed form of the projected `ε²` Jacobian term for `AnglePump`'s orbit is not
  available: it needs the second-order forced response `x₂` (harmonics `0`, `±2ω`) and the
  third derivatives of the field; `AnglePump` gives the first-order response `z` only, and
  `ForcedOrbit.orbit_variational` bounds `R_ε` without expanding it.
* Numerical evidence of the source, not provable here: `χ = 0.272` (dVOC D), `ε = 4.02°` against
  Floquet `4.06°`, the `χ` column of `tab:principal`.

Source: "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05) §1.3
(`χ = ε₁² Re s₂/σ`, "`A₁` 部分"), §2 conclusion 4 (`ε = ε₁(√(1 + 4χ) − 1)/(2χ)`), §5 step 2;
`gfm5_scripts/frame.py` `analyse_pair` (the second-order shift, `A₁` part).

Results.
* Trigonometric sums and homological equations: `freq`, `trig`, `hasDerivAt_trig`,
  `continuous_trig`, `trig_period`, `norm_trig_le`, `trig_mul`, `trig_sub`, `trig_disjSum`,
  `resSet`, `mem_resSet`, `resSet_neg`, `genCoeff`, `resCoeff`, `secular`, `trig_homological`
  (`SecondOrderShift.homological` harmonic by harmonic), `frame_secular`,
  `secular_apply_eq_zero`, `secular_diag`.
* The two transformations: `thirdRem`, `two_stage`, `candidate_identity`; `Data` and its
  `M`, `N`, `sys`, `W`, `Mres`, `idx₂`, `f₂'`, `n₂`, `N₂`, `V`, `Nres`, `Mhat`, `Nhat`, `nearId`,
  `slow`, `flow2`, `cand`, `resid`, `residCore`; `Data.N₂_eq`, `Data.hasDerivAt_W`,
  `Data.hasDerivAt_V`, `Data.exp_smul_diagonal`, `Data.transformed`, `Data.hasDerivAt_nearId`,
  `Data.frame_hat`, `Data.hasDerivAt_flow2`, `Data.hasDerivAt_cand`, `Data.resid_eq`,
  `Data.continuous_residCore`, `Data.continuous_cand`, `Data.norm_sys_le`, `Data.nearId_period`.
* The monodromy: `Data.monodromy_second`, `Data.slow_apply_eq_zero`,
  `Data.norm_nearId_sub_one_le`, `Data.norm_slow_le`, `Data.toBlocks₁₁_slow`,
  `Data.monodromy_fromBlocks`.
* `2 × 2` clusters and estimates: `exists_roots_two`, `roots_two_spec`, `det_quad`,
  `norm_quad_sq`, `norm_quad_le`, `norm_quad_ge`, `norm_quad_sub_ge`, `min_le_of_mul_le`,
  `cluster_lower`, `cluster_lower_eps`, `exists_eig_near_sep`, `norm_diagonal_mulVec_le`,
  `diag_lower`, `rest_lower`, `near_one`, `norm_quadPart_le`, `norm_quadPart_eps`,
  `norm_root_le`, `pseudo_eig`, `norm_comp_le`, `norm_le_blocks`, `norm_smul_one_apply_le`.
* Floquet level: `Data.modal_stable2`, `Data.modal_unstable2`.
* Tongue tip: `tipCoeff`, `slow_sum_prod`, `small_root`, `slow_roots`, `tip_est`,
  `tip_roots_neg`, `tip_roots_pos`, `tipCoeff_std` (`κ₂ = (S₂₀₀ + S₂₁₁)/2 +
  (g S₂₁₀ + ḡ S₂₀₁)/(2G)` for `S₁ = [[−G/2, g/2], [ḡ/2, −G/2]]`), `Data.tip_stable2`,
  `Data.tip_unstable2`, `Data.tip_threshold`.
* The true second-order coefficient: `detuneShift`, `pump`, `pump_M`, `pump_Nhat_diag`
  (`N̂_mm = s₂(m) + δ(m) + N̄_mm`), `pump_Nhat_diag_mathieu` (`N̂_mm = s₂(m)`).

Corrections.
* Five-types §1.3, conclusion 4 and §5 step 2, `χ = ε₁² Re s₂/σ`: the coefficient that sets the
  Floquet threshold is `c = σ₂ + Re κ₂` (`tip_threshold`), not `Re s₂`. For the modal system of a
  forced orbit (`pump`: first-order term `A' + (Ã e^{jωt} + B̃ e^{−jωt})/2`, projected `ε²` term
  `N`), `N̂_mm = s₂(m) + δ(m) + N̄_mm` (`pump_Nhat_diag`): `frame.py` computes only `s₂` (the `A₁`
  part, as its comment says) and omits `δ(m) = Σ_{λ_k ≠ λ_m} A'_mk A'_km/(λ_m − λ_k)` from the
  constant coupling `A' = L A₀' R` and the mean `N̄_mm` of the projected `ε²` Jacobian term. At the
  standard principal tip (`tipCoeff_std`, conjugate-symmetric `S₂`)
  `Re κ₂ = Re N̂_mm + Re(ḡ N̂_{m m̄})/|g|`; the entry `N̂_{m m̄}` collects the harmonic `+1` of
  `N₂` (`λ_m − λ_m̄ = jω`, `mem_resSet`), which arises only from an odd harmonic of `N` or from a
  non-diagonal `A'`.
* When the omission vanishes: `δ(m) = 0` when `A'` couples only modes of equal eigenvalue (a
  diagonal detuning or damping in modal coordinates), `N̄_mm = 0` when the projected `ε²` term has
  no mean diagonal; both hold for a Mathieu-type variational matrix `A₀ + ε Re{A₁ e^{jωt}}`
  exactly (a field `A(u) x + b(u)` with `A` affine in the input), where `N̂_mm = s₂(m)`
  (`pump_Nhat_diag_mathieu`) and the document's `χ` is the Floquet-level coefficient. A field
  linear in the input but nonlinear in the state keeps `N ≠ 0` through the second-order orbit.

Family and connection conclusions.
* None: generic statements about a modulated linear system in modal coordinates; no model family.
-/
noncomputable section
namespace powerlib.ParametricResonance.SecondOrderAveraging

open Matrix Complex Filter Topology Set
open scoped Matrix.Norms.Operator
open SecondOrderShift (gen resPart homological)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Trigonometric matrix sums -/

/-- The complex frequency `j f_a ω` of the harmonic `a` with integer harmonic number `f_a`. -/
def freq {α : Type*} (f : α → ℤ) (ω : ℝ) (a : α) : ℂ := ((f a * ω : ℝ) : ℂ) * I

/-- The trigonometric matrix sum `Σ_{a ∈ K} e^{j f_a ω t} c_a` (integer harmonic numbers `f_a`). -/
def trig {α : Type*} (K : Finset α) (f : α → ℤ) (c : α → Matrix ι ι ℂ) (ω t : ℝ) :
    Matrix ι ι ℂ :=
  ∑ a ∈ K, cexp ((f a * ω * t : ℝ) * I) • c a

omit [DecidableEq ι] in
@[tmio T, powerlib_foundation] theorem hasDerivAt_trig {α : Type*} (K : Finset α) (f : α → ℤ)
    (c : α → Matrix ι ι ℂ) (ω t : ℝ) :
    HasDerivAt (trig K f c ω) (trig K f (fun a => freq f ω a • c a) ω t) t := by
  have h : trig K f c ω = fun s => ∑ a ∈ K, cexp ((f a * ω * s : ℝ) * I) • c a := rfl
  rw [h]
  refine HasDerivAt.fun_sum fun a _ => ?_
  have he : HasDerivAt (fun s : ℝ => cexp ((f a * ω * s : ℝ) * I))
      (cexp ((f a * ω * t : ℝ) * I) * freq f ω a) t := by
    have h1 := (((hasDerivAt_id t).const_mul ((f a : ℝ) * ω)).ofReal_comp.mul_const I).cexp
    simpa only [id, mul_one, freq] using h1
  convert he.smul_const (c a) using 1
  rw [smul_smul]

omit [DecidableEq ι] in
@[tmio T, powerlib_foundation] theorem continuous_trig {α : Type*} (K : Finset α) (f : α → ℤ)
    (c : α → Matrix ι ι ℂ) (ω : ℝ) : Continuous (trig K f c ω) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_trig K f c ω t).continuousAt

omit [Fintype ι] [DecidableEq ι] in
/-- One period of `ω` returns a trigonometric sum to its value at `0`. -/
@[tmio T, powerlib_foundation] theorem trig_period {α : Type*} (K : Finset α) (f : α → ℤ)
    (c : α → Matrix ι ι ℂ) {ω : ℝ} (hω : ω ≠ 0) :
    trig K f c ω (2 * Real.pi / ω) = trig K f c ω 0 := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
  have e : ((f a * ω * (2 * Real.pi / ω) : ℝ) : ℂ) * I = (f a : ℂ) * (2 * Real.pi * I) := by
    push_cast; field_simp
  rw [e, Complex.exp_int_mul_two_pi_mul_I]
  simp

@[tmio T, powerlib_foundation] theorem norm_trig_le {α : Type*} (K : Finset α) (f : α → ℤ)
    (c : α → Matrix ι ι ℂ) (ω t : ℝ) : ‖trig K f c ω t‖ ≤ ∑ a ∈ K, ‖c a‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The product of two trigonometric sums is a trigonometric sum over pairs of harmonics. -/
@[tmio T, powerlib_foundation] theorem trig_mul {α β : Type*} (K : Finset α) (K' : Finset β)
    (f : α → ℤ) (f' : β → ℤ) (c : α → Matrix ι ι ℂ) (c' : β → Matrix ι ι ℂ) (ω t : ℝ) :
    trig K f c ω t * trig K' f' c' ω t =
      trig (K ×ˢ K') (fun p => f p.1 + f' p.2) (fun p => c p.1 * c' p.2) ω t := by
  simp only [trig, Finset.sum_mul_sum, Finset.sum_product, smul_mul_assoc, mul_smul_comm,
    smul_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← Complex.exp_add]
  congr 2
  push_cast
  ring

omit [Fintype ι] [DecidableEq ι] in
@[tmio T, powerlib_foundation] theorem trig_sub {α : Type*} (K : Finset α) (f : α → ℤ)
    (c c' : α → Matrix ι ι ℂ) (ω t : ℝ) :
    trig K f c ω t - trig K f c' ω t = trig K f (fun a => c a - c' a) ω t := by
  simp only [trig, ← Finset.sum_sub_distrib, smul_sub]

omit [Fintype ι] [DecidableEq ι] in
@[tmio T, powerlib_foundation] theorem trig_disjSum {α β : Type*} (K : Finset α)
    (K' : Finset β) (f : α → ℤ) (f' : β → ℤ) (c : α → Matrix ι ι ℂ) (c' : β → Matrix ι ι ℂ)
    (ω t : ℝ) :
    trig (K.disjSum K') (Sum.elim f f') (Sum.elim c c') ω t =
      trig K f c ω t + trig K' f' c' ω t := by
  simp only [trig, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]

/-! ### The homological equation of a trigonometric sum -/

/-- The canonical kept set of the frequency `ν`: the entries with `ν − λ_i + λ_j = 0`, the
couplings that no periodic transformation can remove. -/
def resSet (lam : ι → ℂ) (ν : ℂ) : Finset (ι × ι) := by
  classical exact Finset.univ.filter fun p => ν - lam p.1 + lam p.2 = 0

omit [DecidableEq ι] in
@[tmio T, powerlib_foundation] theorem mem_resSet {lam : ι → ℂ} {ν : ℂ} {i j : ι} :
    (i, j) ∈ resSet lam ν ↔ ν - lam i + lam j = 0 := by
  classical
  simp [resSet]

/-- The generator of the harmonic `a`: `SecondOrderShift.gen` at `ν = j f_a ω` with the canonical
kept set. -/
def genCoeff (lam : ι → ℂ) {α : Type*} (f : α → ℤ) (c : α → Matrix ι ι ℂ) (ω : ℝ) (a : α) :
    Matrix ι ι ℂ :=
  gen lam (c a) (freq f ω a) (resSet lam (freq f ω a))

/-- The kept (secular) part of the harmonic `a`. -/
def resCoeff (lam : ι → ℂ) {α : Type*} (f : α → ℤ) (c : α → Matrix ι ι ℂ) (ω : ℝ) (a : α) :
    Matrix ι ι ℂ :=
  resPart (c a) (resSet lam (freq f ω a))

/-- The secular coefficient `Σ_a` (kept part of the harmonic `a`): constant in the frame
`e^{tΛ}` (`frame_secular`). -/
def secular (lam : ι → ℂ) {α : Type*} (K : Finset α) (f : α → ℤ) (c : α → Matrix ι ι ℂ)
    (ω : ℝ) : Matrix ι ι ℂ :=
  ∑ a ∈ K, resCoeff lam f c ω a

/-- **Homological equation of a trigonometric sum.** With `G = Σ e^{jf_aωt} G_a` (`genCoeff`),
`Ġ = Σ jf_aω e^{jf_aωt} G_a` and the kept part `C_res` (`resCoeff`):
`Λ G − G Λ − Ġ + C = C_res` for every `t` (`homological` harmonic by harmonic). -/
@[tmio T, powerlib_foundation] theorem trig_homological (lam : ι → ℂ) {α : Type*}
    (K : Finset α) (f : α → ℤ) (c : α → Matrix ι ι ℂ) (ω t : ℝ) :
    diagonal lam * trig K f (genCoeff lam f c ω) ω t -
        trig K f (genCoeff lam f c ω) ω t * diagonal lam -
        trig K f (fun a => freq f ω a • genCoeff lam f c ω a) ω t + trig K f c ω t =
      trig K f (resCoeff lam f c ω) ω t := by
  simp only [trig, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := homological (lam := lam) (A := c a) (ν := freq f ω a)
    (S := resSet lam (freq f ω a)) fun i j hij => mt mem_resSet.2 hij
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_sub, ← smul_add, genCoeff, resCoeff, ← h]
  congr 1
  abel

/-- **The secular part is constant in the frame.** `e^{tΛ} Ĉ = C_res(t) e^{tΛ}` with
`Ĉ = secular`, `C_res(t) = Σ e^{jf_aωt}` (kept part of `c_a`): a kept entry has
`λ_i = jf_aω + λ_j`. -/
@[tmio T, powerlib_foundation] theorem frame_secular (lam : ι → ℂ) {α : Type*} (K : Finset α)
    (f : α → ℤ) (c : α → Matrix ι ι ℂ) (ω t : ℝ) :
    diagonal (fun i => cexp (t * lam i)) * secular lam K f c ω =
      trig K f (resCoeff lam f c ω) ω t * diagonal (fun i => cexp (t * lam i)) := by
  ext i j
  simp only [diagonal_mul, mul_diagonal, secular, trig, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [resCoeff, resPart, of_apply]
  split_ifs with h
  · have h' := mem_resSet.1 h
    have e : lam i = freq f ω a + lam j := by linear_combination -h'
    rw [e, mul_add, Complex.exp_add, freq]
    have : ((t : ℂ) * (((f a * ω : ℝ) : ℂ) * I)) = ((f a * ω * t : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this]
    ring
  · simp

/-- The secular coefficient couples only modes with the same multiplier `e^{Tλ}`, `T = 2π/ω`. -/
@[tmio T, powerlib_foundation] theorem secular_apply_eq_zero {lam : ι → ℂ} {α : Type*}
    (K : Finset α) (f : α → ℤ) (c : α → Matrix ι ι ℂ) {ω : ℝ} (hω : ω ≠ 0) {i j : ι}
    (h : cexp ((2 * Real.pi / ω : ℝ) * lam i) ≠ cexp ((2 * Real.pi / ω : ℝ) * lam j)) :
    secular lam K f c ω i j = 0 := by
  simp only [secular, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [resCoeff, resPart, of_apply]
  split_ifs with hm
  · exfalso
    apply h
    have e : lam i = freq f ω a + lam j := by linear_combination -(mem_resSet.1 hm)
    rw [e, mul_add, Complex.exp_add, freq]
    have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
    have : (((2 * Real.pi / ω : ℝ) : ℂ) * (((f a * ω : ℝ) : ℂ) * I)) =
        (f a : ℂ) * (2 * Real.pi * I) := by
      push_cast; field_simp
    rw [this, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  · rfl


/-! ### The two transformations -/

/-- The third-order remainder of the two transformations (`two_stage`). -/
def thirdRem (M N Mr Nr W V : Matrix ι ι ℂ) (ε : ℂ) : Matrix ι ι ℂ :=
  (1 + ε • W) * (Mr * V - V * Mr - ε • (V * Nr)) - W * (M * W - W * Mr + N) +
    ε • ((M * W - W * Mr + N) * V) + N * W * (1 + ε ^ 2 • V)

/-- **The two transformations, ring identity.** If `Ẇ = LW − WL + M − M_r` and
`V̇ = LV − VL + N₂ − N_r` with `N₂ = MW − WM_r + N`, the transformation
`C = (I + εW)(I + ε²V)` satisfies `(L + εM + ε²N)C − Ċ = C(L + εM_r + ε²N_r) + ε³ thirdRem`. -/
@[tmio T, powerlib_foundation] theorem two_stage (L M N Mr Nr W V : Matrix ι ι ℂ) (ε : ℂ) :
    (L + ε • M + ε ^ 2 • N) * ((1 + ε • W) * (1 + ε ^ 2 • V)) -
      (ε • (L * W - W * L + M - Mr) * (1 + ε ^ 2 • V) +
        (1 + ε • W) * (ε ^ 2 • (L * V - V * L + (M * W - W * Mr + N) - Nr))) =
      (1 + ε • W) * (1 + ε ^ 2 • V) * (L + ε • Mr + ε ^ 2 • Nr) +
        ε ^ 3 • thirdRem M N Mr Nr W V ε := by
  simp only [thirdRem, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub, smul_mul_assoc,
    mul_smul_comm, smul_smul, one_mul, mul_one, Matrix.mul_assoc]
  module

/-- **The candidate solution, ring identity.** With `C`, `Ċ` as in `two_stage`, a frame `E` with
`EL = LE`, `E M̂ = M_r E`, `E N̂ = N_r E`, `B = εM̂ + ε²N̂` and `p = I + tB + (t²/2)B²`:
`Ċ E p + C (E L) p + C E (B + tB²) = (L + εM + ε²N + ε³R)(C E p) − Res`, with the residual
`Res = ε³(R C E p + thirdRem E p) + (t²/2) C E B³`. -/
@[tmio T, powerlib_foundation] theorem candidate_identity
    {L M N Mr Nr W V Mh Nh E R C C' B p : Matrix ι ι ℂ} {ε t : ℂ}
    (hEL : E * L = L * E) (hEM : E * Mh = Mr * E) (hEN : E * Nh = Nr * E)
    (hB : B = ε • Mh + ε ^ 2 • Nh) (hC : C = (1 + ε • W) * (1 + ε ^ 2 • V))
    (hC' : C' = ε • (L * W - W * L + M - Mr) * (1 + ε ^ 2 • V) +
        (1 + ε • W) * (ε ^ 2 • (L * V - V * L + (M * W - W * Mr + N) - Nr)))
    (hp : p = 1 + t • B + (t ^ 2 / 2) • (B * B)) :
    C' * E * p + C * (E * L) * p + C * E * (B + t • (B * B)) =
      (L + ε • M + ε ^ 2 • N + ε ^ 3 • R) * (C * E * p) -
        (ε ^ 3 • (R * (C * E * p) + thirdRem M N Mr Nr W V ε * E * p) +
          (t ^ 2 / 2) • (C * E * (B * B * B))) := by
  have h1 : E * B = (ε • Mr + ε ^ 2 • Nr) * E := by
    rw [hB, Matrix.mul_add, mul_smul_comm, mul_smul_comm, hEM, hEN, Matrix.add_mul,
      smul_mul_assoc, smul_mul_assoc]
  have h2 : E * (B + t • (B * B)) = E * B * p - (t ^ 2 / 2) • (E * (B * B * B)) := by
    rw [hp]
    simp only [Matrix.mul_add, mul_smul_comm, Matrix.mul_one, Matrix.mul_assoc]
    module
  have hX : C' = (L + ε • M + ε ^ 2 • N) * C - C * (L + ε • Mr + ε ^ 2 • Nr) -
      ε ^ 3 • thirdRem M N Mr Nr W V ε := by
    rw [hC, hC']
    have := two_stage L M N Mr Nr W V ε
    rw [← sub_eq_iff_eq_add] at this
    rw [← this]
    abel
  rw [Matrix.mul_assoc C E, h2, h1, hEL, hX]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, smul_add,
    smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc]
  abel


/-! ### The modal system and its two transformations -/

/-- The data of the modal system `ẋ = (Λ + εM(t) + ε²N(t) + ε³R(t))x`: `Λ = diag λ`,
`M(t) = Σ_{a∈K} e^{jf_aωt} m_a`, `N(t) = Σ_{b∈K₂} e^{jf₂_bωt} n_b` (integer harmonic numbers). -/
structure Data (ι α β : Type*) where
  /-- The modal eigenvalues, `Λ = diag λ`. -/
  lam : ι → ℂ
  /-- The harmonics of the first-order term. -/
  K : Finset α
  /-- Their harmonic numbers. -/
  f : α → ℤ
  /-- Their coefficients. -/
  m : α → Matrix ι ι ℂ
  /-- The harmonics of the second-order term. -/
  K₂ : Finset β
  /-- Their harmonic numbers. -/
  f₂ : β → ℤ
  /-- Their coefficients. -/
  n : β → Matrix ι ι ℂ
  /-- The fundamental frequency, period `T = 2π/ω`. -/
  ω : ℝ

namespace Data

variable {α β : Type*} (d : Data ι α β)

/-- The first-order term `M(t)`. -/
def M (t : ℝ) : Matrix ι ι ℂ := trig d.K d.f d.m d.ω t

/-- The second-order term `N(t)`. -/
def N (t : ℝ) : Matrix ι ι ℂ := trig d.K₂ d.f₂ d.n d.ω t

/-- The system matrix `Λ + εM(t) + ε²N(t) + ε³R(t)`. -/
def sys (ε : ℝ) (R : ℝ → Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  diagonal d.lam + (ε : ℂ) • d.M t + (ε : ℂ) ^ 2 • d.N t + (ε : ℂ) ^ 3 • R t

/-- The first generator `W(t)` (`genCoeff` harmonic by harmonic). -/
def W (t : ℝ) : Matrix ι ι ℂ := trig d.K d.f (genCoeff d.lam d.f d.m d.ω) d.ω t

/-- The resonant first-order couplings `M_res(t)` that `W` cannot remove. -/
def Mres (t : ℝ) : Matrix ι ι ℂ := trig d.K d.f (resCoeff d.lam d.f d.m d.ω) d.ω t

/-- The harmonics of the second-order coefficient `N₂ = MW − WM_res + N`: pairs of first-order
harmonics and the harmonics of `N`. -/
def idx₂ : Finset ((α × α) ⊕ β) := (d.K ×ˢ d.K).disjSum d.K₂

/-- The harmonic numbers of `N₂`. -/
def f₂' : (α × α) ⊕ β → ℤ := Sum.elim (fun p => d.f p.1 + d.f p.2) d.f₂

/-- The coefficients of `N₂`: `m_a G_b − G_a (m_b)_res` on pairs, `n_b` on `K₂`. -/
def n₂ : (α × α) ⊕ β → Matrix ι ι ℂ :=
  Sum.elim (fun p => d.m p.1 * genCoeff d.lam d.f d.m d.ω p.2 -
    genCoeff d.lam d.f d.m d.ω p.1 * resCoeff d.lam d.f d.m d.ω p.2) d.n

/-- The second-order coefficient `N₂(t)` after the first transformation (`N₂_eq`). -/
def N₂ (t : ℝ) : Matrix ι ι ℂ := trig d.idx₂ d.f₂' d.n₂ d.ω t

/-- The second generator `V(t)`: it removes every non-resonant harmonic of `N₂`. -/
def V (t : ℝ) : Matrix ι ι ℂ := trig d.idx₂ d.f₂' (genCoeff d.lam d.f₂' d.n₂ d.ω) d.ω t

/-- The resonant part `N_res(t)` of `N₂`. -/
def Nres (t : ℝ) : Matrix ι ι ℂ := trig d.idx₂ d.f₂' (resCoeff d.lam d.f₂' d.n₂ d.ω) d.ω t

/-- The constant first-order coefficient `M̂` in the frame `e^{tΛ}`. -/
def Mhat : Matrix ι ι ℂ := secular d.lam d.K d.f d.m d.ω

/-- The constant second-order coefficient `N̂` in the frame `e^{tΛ}`. -/
def Nhat : Matrix ι ι ℂ := secular d.lam d.idx₂ d.f₂' d.n₂ d.ω

/-- The periodic transformation `C(t) = (I + εW(t))(I + ε²V(t))`. -/
def nearId (ε t : ℝ) : Matrix ι ι ℂ := (1 + (ε : ℂ) • d.W t) * (1 + (ε : ℂ) ^ 2 • d.V t)

/-- The second-order slow flow `B = εM̂ + ε²N̂`. -/
def slow (ε : ℝ) : Matrix ι ι ℂ := (ε : ℂ) • d.Mhat + (ε : ℂ) ^ 2 • d.Nhat

/-- The quadratic Taylor polynomial `I + tB + (t²/2)B²` of `e^{tB}`. -/
def flow2 (ε t : ℝ) : Matrix ι ι ℂ :=
  1 + (t : ℂ) • d.slow ε + ((t : ℂ) ^ 2 / 2) • (d.slow ε * d.slow ε)

/-- **The second-order coefficient after the first transformation.**
`N₂(t) = M(t)W(t) − W(t)M_res(t) + N(t)` (`trig_mul`, `trig_sub`, `trig_disjSum`). -/
@[tmio T, powerlib_foundation] theorem N₂_eq (t : ℝ) :
    d.N₂ t = d.M t * d.W t - d.W t * d.Mres t + d.N t := by
  rw [M, W, Mres, N, trig_mul, trig_mul, trig_sub, ← trig_disjSum]
  rfl

/-- The first generator solves its homological equation: `Ẇ = ΛW − WΛ + M − M_res`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_W (t : ℝ) :
    HasDerivAt d.W (diagonal d.lam * d.W t - d.W t * diagonal d.lam + d.M t - d.Mres t) t := by
  have h := trig_homological d.lam d.K d.f d.m d.ω t
  have e : diagonal d.lam * d.W t - d.W t * diagonal d.lam + d.M t - d.Mres t =
      trig d.K d.f (fun a => freq d.f d.ω a • genCoeff d.lam d.f d.m d.ω a) d.ω t := by
    rw [W, M, Mres, ← h]; abel
  rw [e]
  exact hasDerivAt_trig _ _ _ _ _

/-- The second generator solves its homological equation: `V̇ = ΛV − VΛ + N₂ − N_res`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_V (t : ℝ) :
    HasDerivAt d.V (diagonal d.lam * d.V t - d.V t * diagonal d.lam + d.N₂ t - d.Nres t) t := by
  have h := trig_homological d.lam d.idx₂ d.f₂' d.n₂ d.ω t
  have e : diagonal d.lam * d.V t - d.V t * diagonal d.lam + d.N₂ t - d.Nres t =
      trig d.idx₂ d.f₂' (fun a => freq d.f₂' d.ω a • genCoeff d.lam d.f₂' d.n₂ d.ω a) d.ω t := by
    rw [V, N₂, Nres, ← h]; abel
  rw [e]
  exact hasDerivAt_trig _ _ _ _ _

/-- The frame `e^{tΛ} = diag(e^{tλ_i})`. -/
@[tmio T, powerlib_foundation] theorem exp_smul_diagonal (lam : ι → ℂ) (t : ℝ) :
    NormedSpace.exp (t • diagonal lam) = diagonal fun i => cexp (t * lam i) := by
  rw [← diagonal_smul, CombinationAveraging.exp_diagonal_apply]
  congr 1

/-- **The exact transformed system.** `x = C(t) y` with `C = (I + εW)(I + ε²V)` turns
`ẋ = (Λ + εM + ε²N + ε³R) x` into `ẏ = (Λ + εM_res + ε²N_res + ε³C⁻¹(RC + thirdRem)) y`:
`A C − Ċ = C(Λ + εM_res + ε²N_res) + ε³(R C + thirdRem)`, where `Ċ` is the derivative of
`nearId` (`hasDerivAt_nearId`). -/
@[tmio T, powerlib_foundation] theorem transformed (ε : ℝ) (R : ℝ → Matrix ι ι ℂ) (t : ℝ) :
    d.sys ε R t * d.nearId ε t -
        ((ε : ℂ) • (diagonal d.lam * d.W t - d.W t * diagonal d.lam + d.M t - d.Mres t) *
            (1 + (ε : ℂ) ^ 2 • d.V t) +
          (1 + (ε : ℂ) • d.W t) * ((ε : ℂ) ^ 2 •
            (diagonal d.lam * d.V t - d.V t * diagonal d.lam + d.N₂ t - d.Nres t))) =
      d.nearId ε t * (diagonal d.lam + (ε : ℂ) • d.Mres t + (ε : ℂ) ^ 2 • d.Nres t) +
        (ε : ℂ) ^ 3 • (R t * d.nearId ε t +
          thirdRem (d.M t) (d.N t) (d.Mres t) (d.Nres t) (d.W t) (d.V t) ε) := by
  have h := two_stage (diagonal d.lam) (d.M t) (d.N t) (d.Mres t) (d.Nres t) (d.W t) (d.V t) ε
  rw [← d.N₂_eq t, ← nearId] at h
  rw [sys, Matrix.add_mul _ ((ε : ℂ) ^ 3 • R t), smul_mul_assoc, smul_add,
    add_sub_right_comm _ ((ε : ℂ) ^ 3 • (R t * _)), h]
  abel

/-- The derivative of the transformation `C(t)`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_nearId (ε t : ℝ) :
    HasDerivAt (d.nearId ε)
      ((ε : ℂ) • (diagonal d.lam * d.W t - d.W t * diagonal d.lam + d.M t - d.Mres t) *
            (1 + (ε : ℂ) ^ 2 • d.V t) +
          (1 + (ε : ℂ) • d.W t) * ((ε : ℂ) ^ 2 •
            (diagonal d.lam * d.V t - d.V t * diagonal d.lam + d.N₂ t - d.Nres t))) t := by
  have h1 := ((d.hasDerivAt_W t).const_smul (ε : ℂ)).const_add 1
  have h2 := ((d.hasDerivAt_V t).const_smul ((ε : ℂ) ^ 2)).const_add 1
  exact h1.mul h2

/-- **The secular parts are constant in the frame.** `e^{tΛ} M̂ = M_res(t) e^{tΛ}` and
`e^{tΛ} N̂ = N_res(t) e^{tΛ}`: in `y = e^{tΛ} z` the resonant couplings are the constants `M̂`, `N̂`
(`frame_secular`). -/
@[tmio T, powerlib_foundation] theorem frame_hat (t : ℝ) :
    NormedSpace.exp (t • diagonal d.lam) * d.Mhat =
        d.Mres t * NormedSpace.exp (t • diagonal d.lam) ∧
      NormedSpace.exp (t • diagonal d.lam) * d.Nhat =
        d.Nres t * NormedSpace.exp (t • diagonal d.lam) := by
  rw [exp_smul_diagonal]
  exact ⟨frame_secular _ _ _ _ _ _, frame_secular _ _ _ _ _ _⟩


/-- The candidate solution `Y(t) = C(t) e^{tΛ} (I + tB + (t²/2)B²)`, `B = εM̂ + ε²N̂`. -/
def cand (ε t : ℝ) : Matrix ι ι ℂ :=
  d.nearId ε t * NormedSpace.exp (t • diagonal d.lam) * d.flow2 ε t

/-- The residual of the candidate (`hasDerivAt_cand`):
`ε³(R Y + thirdRem e^{tΛ} p) + (t²/2) C e^{tΛ} B³`. -/
def resid (ε : ℝ) (R : ℝ → Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  (ε : ℂ) ^ 3 • (R t * d.cand ε t + thirdRem (d.M t) (d.N t) (d.Mres t) (d.Nres t) (d.W t)
      (d.V t) ε * NormedSpace.exp (t • diagonal d.lam) * d.flow2 ε t) +
    ((t : ℂ) ^ 2 / 2) • (d.nearId ε t * NormedSpace.exp (t • diagonal d.lam) *
      (d.slow ε * d.slow ε * d.slow ε))

/-- The derivative of `I + tB + (t²/2)B²`. -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_flow2 (ε t : ℝ) :
    HasDerivAt (d.flow2 ε) (d.slow ε + (t : ℂ) • (d.slow ε * d.slow ε)) t := by
  have hs : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have h1 := hs.smul_const (d.slow ε)
  have h2 := ((hs.pow 2).div_const 2).smul_const (d.slow ε * d.slow ε)
  have h := ((hasDerivAt_const t (1 : Matrix ι ι ℂ)).add h1).add h2
  refine h.congr_deriv ?_
  simp only [zero_add, one_smul, Nat.cast_ofNat, mul_one]
  congr 2
  ring

/-- **The candidate nearly solves the system.** `Ẏ = A(t) Y − Res(t)` (`candidate_identity`,
`transformed`, `frame_hat`). -/
@[tmio T, powerlib_foundation] theorem hasDerivAt_cand (ε : ℝ) (R : ℝ → Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (d.cand ε) (d.sys ε R t * d.cand ε t - d.resid ε R t) t := by
  have hE := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (diagonal d.lam) t
  have h := ((d.hasDerivAt_nearId ε t).mul hE).mul (d.hasDerivAt_flow2 ε t)
  refine h.congr_deriv ?_
  have hEL : NormedSpace.exp (t • diagonal d.lam) * diagonal d.lam =
      diagonal d.lam * NormedSpace.exp (t • diagonal d.lam) := by
    rw [exp_smul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    ring
  have key := candidate_identity (L := diagonal d.lam) (M := d.M t) (N := d.N t) (W := d.W t)
    (V := d.V t) (ε := (ε : ℂ)) (R := R t) (t := (t : ℂ)) (C := d.nearId ε t) (B := d.slow ε)
    (p := d.flow2 ε t) hEL (d.frame_hat t).1 (d.frame_hat t).2 rfl rfl rfl rfl
  rw [hEL, ← Matrix.add_mul, ← d.N₂_eq t] at key
  exact key


/-- The residual without its factor `ε³` (`resid_eq`). -/
def residCore (ε : ℝ) (t : ℝ) : Matrix ι ι ℂ :=
  thirdRem (d.M t) (d.N t) (d.Mres t) (d.Nres t) (d.W t) (d.V t) ε *
      NormedSpace.exp (t • diagonal d.lam) * d.flow2 ε t +
    ((t : ℂ) ^ 2 / 2) • (d.nearId ε t * NormedSpace.exp (t • diagonal d.lam) *
      ((d.Mhat + (ε : ℂ) • d.Nhat) * (d.Mhat + (ε : ℂ) • d.Nhat) * (d.Mhat + (ε : ℂ) • d.Nhat)))

@[tmio T, powerlib_foundation] theorem resid_eq (ε : ℝ) (R : ℝ → Matrix ι ι ℂ) (t : ℝ) :
    d.resid ε R t = (ε : ℂ) ^ 3 • (R t * d.cand ε t + d.residCore ε t) := by
  have hs : d.slow ε = (ε : ℂ) • (d.Mhat + (ε : ℂ) • d.Nhat) := by
    rw [slow, smul_add, smul_smul, pow_two]
  have h3 : (ε : ℂ) • (d.Mhat + (ε : ℂ) • d.Nhat) * ((ε : ℂ) • (d.Mhat + (ε : ℂ) • d.Nhat)) *
      ((ε : ℂ) • (d.Mhat + (ε : ℂ) • d.Nhat)) = (ε : ℂ) ^ 3 • ((d.Mhat + (ε : ℂ) • d.Nhat) *
        (d.Mhat + (ε : ℂ) • d.Nhat) * (d.Mhat + (ε : ℂ) • d.Nhat)) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    ring_nf
  rw [resid, residCore, hs, h3, mul_smul_comm]
  module

@[tmio T, powerlib_foundation] theorem continuous_residCore :
    Continuous fun q : ℝ × ℝ => d.residCore q.1 q.2 := by
  have hs : Continuous fun q : ℝ × ℝ => q.2 := continuous_snd
  have hM := (continuous_trig d.K d.f d.m d.ω).comp hs
  have hN := (continuous_trig d.K₂ d.f₂ d.n d.ω).comp hs
  have hMr := (continuous_trig d.K d.f (resCoeff d.lam d.f d.m d.ω) d.ω).comp hs
  have hNr := (continuous_trig d.idx₂ d.f₂' (resCoeff d.lam d.f₂' d.n₂ d.ω) d.ω).comp hs
  have hW := (continuous_trig d.K d.f (genCoeff d.lam d.f d.m d.ω) d.ω).comp hs
  have hV := (continuous_trig d.idx₂ d.f₂' (genCoeff d.lam d.f₂' d.n₂ d.ω) d.ω).comp hs
  have hE : Continuous fun q : ℝ × ℝ => NormedSpace.exp (q.2 • diagonal d.lam) :=
    (continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (diagonal d.lam) t).continuousAt).comp hs
  simp only [Function.comp_def] at hM hN hMr hNr hW hV
  unfold residCore thirdRem flow2 slow nearId
  simp only [M, N, Mres, Nres, W, V]
  fun_prop


@[tmio T, powerlib_foundation] theorem continuous_cand :
    Continuous fun q : ℝ × ℝ => d.cand q.1 q.2 := by
  have hs : Continuous fun q : ℝ × ℝ => q.2 := continuous_snd
  have hW := (continuous_trig d.K d.f (genCoeff d.lam d.f d.m d.ω) d.ω).comp hs
  have hV := (continuous_trig d.idx₂ d.f₂' (genCoeff d.lam d.f₂' d.n₂ d.ω) d.ω).comp hs
  have hE : Continuous fun q : ℝ × ℝ => NormedSpace.exp (q.2 • diagonal d.lam) :=
    (continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (diagonal d.lam) t).continuousAt).comp hs
  simp only [Function.comp_def] at hW hV
  unfold cand flow2 slow nearId
  simp only [W, V]
  fun_prop

/-- `‖Λ + εM + ε²N + ε³R‖ ≤ ‖Λ‖ + Σ‖m_a‖ + Σ‖n_b‖ + C_R` for `0 ≤ ε ≤ 1`. -/
@[tmio T, powerlib_foundation] theorem norm_sys_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (R : ℝ → Matrix ι ι ℂ) (t : ℝ) {CR : ℝ} (hR : ‖R t‖ ≤ CR) :
    ‖d.sys ε R t‖ ≤ ‖diagonal d.lam‖ + ∑ a ∈ d.K, ‖d.m a‖ + ∑ b ∈ d.K₂, ‖d.n b‖ + CR := by
  have hp : ∀ k : ℕ, ‖(ε : ℂ) ^ k‖ ≤ 1 := fun k => by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hε0]
    exact pow_le_one₀ hε0 hε1
  have h1 : ‖(ε : ℂ) • d.M t‖ ≤ ∑ a ∈ d.K, ‖d.m a‖ := by
    rw [norm_smul]
    have := hp 1
    rw [pow_one] at this
    exact (mul_le_of_le_one_left (norm_nonneg _) this).trans (norm_trig_le _ _ _ _ _)
  have h2 : ‖(ε : ℂ) ^ 2 • d.N t‖ ≤ ∑ b ∈ d.K₂, ‖d.n b‖ := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hp 2)).trans (norm_trig_le _ _ _ _ _)
  have h3 : ‖(ε : ℂ) ^ 3 • R t‖ ≤ CR := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hp 3)).trans hR
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add le_rfl h1)) h2)) h3)

/-- `C(t)` is `T`-periodic. -/
@[tmio T, powerlib_foundation] theorem nearId_period (hω : d.ω ≠ 0) (ε : ℝ) :
    d.nearId ε (2 * Real.pi / d.ω) = d.nearId ε 0 := by
  simp only [nearId, W, V, trig_period _ _ _ hω]

/-- **The monodromy to `O(ε³)`.** For `0 ≤ ε ≤ 1`, any `R` with `‖R(t)‖ ≤ C_R` on `[0, T]`
(`T = 2π/ω`) and any fundamental matrix `X` of `ẋ = (Λ + εM + ε²N + ε³R) x` with `X(0) = I`:
`‖X(T) C₀ − C₀ e^{TΛ} (I + TB + (T²/2)B²)‖ ≤ K_m ε³`, `C₀ = C(0)`, `B = εM̂ + ε²N̂`, with `K_m`
independent of `ε` and `R`. In the coordinates `C₀`, the monodromy is `e^{TΛ}e^{TB} + O(ε³)`
(Grönwall on `X(t)C₀ − Y(t)`, `hasDerivAt_cand`). -/
@[tmio T, powerlib_foundation] theorem monodromy_second (hω : 0 < d.ω) (CR : ℝ) :
    ∃ Km : ℝ, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ R : ℝ → Matrix ι ι ℂ,
      (∀ t ∈ Icc 0 (2 * Real.pi / d.ω), ‖R t‖ ≤ CR) → ∀ X : ℝ → Matrix ι ι ℂ, X 0 = 1 →
      (∀ t, HasDerivAt X (d.sys ε R t * X t) t) →
      ‖X (2 * Real.pi / d.ω) * d.nearId ε 0 - d.nearId ε 0 *
          NormedSpace.exp ((2 * Real.pi / d.ω) • diagonal d.lam) *
          d.flow2 ε (2 * Real.pi / d.ω)‖ ≤ Km * ε ^ 3 := by
  set T := 2 * Real.pi / d.ω with hT
  have hT0 : 0 ≤ T := by positivity
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 T :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hT0⟩⟩
  obtain ⟨bG, hbG⟩ := hcomp.exists_bound_of_continuousOn d.continuous_residCore.continuousOn
  obtain ⟨bY, hbY⟩ := hcomp.exists_bound_of_continuousOn d.continuous_cand.continuousOn
  have hbY0 : 0 ≤ bY := (norm_nonneg _).trans (hbY _ h00)
  have hbG0 : 0 ≤ bG := (norm_nonneg _).trans (hbG _ h00)
  set KA := ‖diagonal d.lam‖ + ∑ a ∈ d.K, ‖d.m a‖ + ∑ b ∈ d.K₂, ‖d.n b‖ + |CR| with hKA
  refine ⟨(|CR| * bY + bG) * gronwallBound 0 KA 1 T, fun ε hε0 hε1 R hR X hX0 hX => ?_⟩
  set C₀ := d.nearId ε 0 with hC₀
  set F : ℝ → Matrix ι ι ℂ := fun t => X t * C₀ - d.cand ε t with hFdef
  have hF : ∀ t, HasDerivAt F (d.sys ε R t * F t + d.resid ε R t) t := by
    intro t
    refine (((hX t).mul_const C₀).sub (d.hasDerivAt_cand ε R t)).congr_deriv ?_
    simp only [hFdef, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hF0 : F 0 = 0 := by
    simp only [hFdef, hX0, cand, flow2, zero_smul, NormedSpace.exp_zero, Matrix.one_mul,
      Matrix.mul_one, Complex.ofReal_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, sub_self, hC₀]
  have hbound : ∀ t ∈ Ico 0 T, ‖d.sys ε R t * F t + d.resid ε R t‖ ≤
      KA * ‖F t‖ + ε ^ 3 * (|CR| * bY + bG) := by
    intro t ht
    have htI : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    have hq : (ε, t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 T := ⟨⟨hε0, hε1⟩, htI⟩
    have hRt : ‖R t‖ ≤ |CR| := (hR t htI).trans (le_abs_self _)
    have hA : ‖d.sys ε R t‖ ≤ KA := d.norm_sys_le hε0 hε1 R t hRt
    have hGt : ‖d.residCore ε t‖ ≤ bG := hbG (ε, t) hq
    have hYt : ‖d.cand ε t‖ ≤ bY := hbY (ε, t) hq
    have hRY : ‖R t * d.cand ε t‖ ≤ |CR| * bY :=
      (norm_mul_le _ _).trans (mul_le_mul hRt hYt (norm_nonneg _) (abs_nonneg _))
    have hsum : ‖R t * d.cand ε t + d.residCore ε t‖ ≤ |CR| * bY + bG :=
      (norm_add_le _ _).trans (add_le_add hRY hGt)
    have hres : ‖d.resid ε R t‖ ≤ ε ^ 3 * (|CR| * bY + bG) := by
      rw [resid_eq, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε0]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    refine (norm_add_le _ _).trans (add_le_add ?_ hres)
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := F)
    (f' := fun t => d.sys ε R t * F t + d.resid ε R t) (δ := 0) (K := KA)
    (ε := ε ^ 3 * (|CR| * bY + bG)) (a := 0) (b := T)
    (fun t _ => (hF t).continuousAt.continuousWithinAt) (fun t _ => (hF t).hasDerivWithinAt)
    (by rw [hF0, norm_zero]) hbound T ⟨hT0, le_rfl⟩
  rw [sub_zero, Dynamics.gronwallBound_zero_eq_mul] at hg
  have hFT : F T = X T * C₀ - C₀ * NormedSpace.exp (T • diagonal d.lam) * d.flow2 ε T := by
    simp only [hFdef, cand, hT, d.nearId_period hω.ne', hC₀]
  rw [hFT] at hg
  calc _ ≤ ε ^ 3 * (|CR| * bY + bG) * gronwallBound 0 KA 1 T := hg
    _ = _ := by ring

end Data

/-! ### `2 × 2` second-order clusters -/

/-- The characteristic polynomial of a `2 × 2` complex matrix splits. -/
@[tmio T, powerlib_foundation] theorem exists_roots_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ y₁ y₂ : ℂ, ∀ z : ℂ,
      (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).det = (z - y₁) * (z - y₂) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (A.trace ^ 2 - 4 * A.det)
  refine ⟨(A.trace + s) / 2, (A.trace - s) / 2, fun z => ?_⟩
  rw [trace_fin_two, det_fin_two A] at hs
  rw [det_fin_two, trace_fin_two]
  simp [one_apply]
  linear_combination (-1 / 4 : ℂ) * hs

/-- The roots of `det(z − A)` have sum `tr A` and product `det A`. -/
@[tmio T, powerlib_foundation] theorem roots_two_spec {A : Matrix (Fin 2) (Fin 2) ℂ} {y₁ y₂ : ℂ}
    (h : ∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).det = (z - y₁) * (z - y₂)) :
    A.trace = y₁ + y₂ ∧ A.det = y₁ * y₂ := by
  have h0 := h 0
  have h1 := h 1
  rw [det_fin_two] at h0 h1
  simp [one_apply] at h0 h1
  rw [trace_fin_two, det_fin_two]
  constructor
  · linear_combination h0 - h1
  · linear_combination h0

/-- **The eigenvalues of `c q(τB)`**, `q(x) = 1 + x + x²/2`, are `c q(τν₁)`, `c q(τν₂)` for the
eigenvalues `ν₁`, `ν₂` of a `2 × 2` matrix `B` (Cayley–Hamilton). -/
@[tmio T, powerlib_foundation] theorem det_quad {B : Matrix (Fin 2) (Fin 2) ℂ} {ν₁ ν₂ : ℂ}
    (h : ∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - B).det = (z - ν₁) * (z - ν₂))
    (μ c τ : ℂ) :
    (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - c • (1 + τ • B + (τ ^ 2 / 2) • (B * B))).det =
      (μ - c * (1 + τ * ν₁ + (τ * ν₁) ^ 2 / 2)) * (μ - c * (1 + τ * ν₂ + (τ * ν₂) ^ 2 / 2)) := by
  obtain ⟨ht, hd⟩ := roots_two_spec h
  rw [trace_fin_two] at ht
  rw [det_fin_two] at hd
  have e : (μ - c * (1 + τ * ν₁ + (τ * ν₁) ^ 2 / 2)) * (μ - c * (1 + τ * ν₂ + (τ * ν₂) ^ 2 / 2)) =
      μ ^ 2 - c * μ * (2 + τ * (ν₁ + ν₂) + ((τ * (ν₁ + ν₂)) ^ 2 - 2 * τ ^ 2 * (ν₁ * ν₂)) / 2) +
        c ^ 2 * (1 + τ * (ν₁ + ν₂) + (τ * (ν₁ + ν₂)) ^ 2 / 2 +
          τ ^ 2 * (ν₁ * ν₂) * (τ * (ν₁ + ν₂)) / 2 + (τ ^ 2 * (ν₁ * ν₂)) ^ 2 / 4) := by ring
  rw [e, ← ht, ← hd, det_fin_two]
  simp [one_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- `|1 + z + z²/2|² = 1 + 2x + 2x² + x|z|² + |z|⁴/4`, `x = Re z`. -/
@[tmio T, powerlib_foundation] theorem norm_quad_sq (z : ℂ) :
    ‖1 + z + z ^ 2 / 2‖ ^ 2 =
      1 + 2 * z.re + 2 * z.re ^ 2 + z.re * ‖z‖ ^ 2 + ‖z‖ ^ 4 / 4 := by
  have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h4 : ‖z‖ ^ 4 = (z.re ^ 2 + z.im ^ 2) ^ 2 := by rw [← h2]; ring
  rw [h4, h2, Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]
  ring

/-- A slow-flow root with `Re z ≤ −a` gives `|q(z)| ≤ 1 − a/4` when `|z| ≤ 1/2`, `|z|⁴ ≤ 2a`. -/
@[tmio T, powerlib_foundation] theorem norm_quad_le {z : ℂ} {a : ℝ} (hx : z.re ≤ -a)
    (hr : ‖z‖ ≤ 1 / 2) (hr4 : ‖z‖ ^ 4 ≤ 2 * a) : ‖1 + z + z ^ 2 / 2‖ ≤ 1 - a / 4 := by
  have hsq := norm_quad_sq z
  have hxr : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hx0 : z.re ≤ 0 := by nlinarith [norm_nonneg z, pow_nonneg (norm_nonneg z) 4]
  have hxa : a ≤ 1 / 2 := by
    have := neg_abs_le z.re
    linarith
  have hr2 : z.re * ‖z‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0 (sq_nonneg _)
  have hxx : 2 * z.re ^ 2 ≤ -z.re := by
    rw [abs_le] at hxr
    nlinarith
  have h1 : ‖1 + z + z ^ 2 / 2‖ ^ 2 ≤ (1 - a / 4) ^ 2 := by
    rw [hsq]; nlinarith
  nlinarith [norm_nonneg (1 + z + z ^ 2 / 2)]

/-- A slow-flow root with `Re z ≥ a ≥ 0` gives `|q(z)| ≥ 1 + a/2` when `|z| ≤ 1/2`. -/
@[tmio T, powerlib_foundation] theorem norm_quad_ge {z : ℂ} {a : ℝ} (ha : 0 ≤ a) (hx : a ≤ z.re)
    (hr : ‖z‖ ≤ 1 / 2) : 1 + a / 2 ≤ ‖1 + z + z ^ 2 / 2‖ := by
  have hsq := norm_quad_sq z
  have hxr : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hx1 : z.re ≤ 1 / 2 := (le_abs_self _).trans (hxr.trans hr)
  have h1 : (1 + a / 2) ^ 2 ≤ ‖1 + z + z ^ 2 / 2‖ ^ 2 := by
    rw [hsq]
    nlinarith [sq_nonneg z.re, mul_nonneg (by linarith : (0 : ℝ) ≤ z.re) (sq_nonneg ‖z‖),
      pow_nonneg (norm_nonneg z) 4]
  nlinarith [norm_nonneg (1 + z + z ^ 2 / 2)]

/-- `q` separates: `|q(z₁) − q(z₂)| ≥ |z₁ − z₂|/2` for `|z₁|, |z₂| ≤ 1/2`. -/
@[tmio T, powerlib_foundation] theorem norm_quad_sub_ge {z₁ z₂ : ℂ} (h₁ : ‖z₁‖ ≤ 1 / 2)
    (h₂ : ‖z₂‖ ≤ 1 / 2) :
    ‖z₁ - z₂‖ / 2 ≤ ‖(1 + z₁ + z₁ ^ 2 / 2) - (1 + z₂ + z₂ ^ 2 / 2)‖ := by
  have e : (1 + z₁ + z₁ ^ 2 / 2) - (1 + z₂ + z₂ ^ 2 / 2) = (z₁ - z₂) * (1 + (z₁ + z₂) / 2) := by
    ring
  have hb : 1 / 2 ≤ ‖1 + (z₁ + z₂) / 2‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-((z₁ + z₂) / 2))
    rw [sub_neg_eq_add, norm_one, norm_neg, norm_div, Complex.norm_two] at h
    have := norm_add_le z₁ z₂
    linarith
  rw [e, norm_mul]
  nlinarith [norm_nonneg (z₁ - z₂)]

/-- If `|a − x₁| + |a − x₂| ≥ s > 0` and `|a − x₁||a − x₂| ≤ η`, one of the distances is at most
`2η/s`. -/
@[tmio T, powerlib_foundation] theorem min_le_of_mul_le {a x₁ x₂ : ℂ} {η s : ℝ} (hs : 0 < s)
    (hsum : s ≤ ‖a - x₁‖ + ‖a - x₂‖) (h : ‖(a - x₁) * (a - x₂)‖ ≤ η) :
    ‖a - x₁‖ ≤ 2 * η / s ∨ ‖a - x₂‖ ≤ 2 * η / s := by
  rw [norm_mul] at h
  rw [le_div_iff₀ hs, le_div_iff₀ hs]
  rcases le_total ‖a - x₁‖ ‖a - x₂‖ with h12 | h12
  · left; nlinarith [norm_nonneg (a - x₁)]
  · right; nlinarith [norm_nonneg (a - x₂)]


/-- **No eigenvalue outside the unit circle near a contracting second-order cluster.** For a
`2 × 2` matrix `B` with eigenvalues `ν₁`, `ν₂`, `|c| = 1`, `|q(τν_i)| ≤ 1 − κ`,
`|q(τν₁) − q(τν₂)| ≥ s` and `‖τB + (τ²/2)B²‖ ≤ Q`: every `|μ| ≥ 1` has
`‖(μ − c q(τB)) w‖ > η‖w‖` once `4(η + 2Q)η < κ s` (`det_norm_le`, `det_quad`,
`min_le_of_mul_le`). -/
@[tmio T, powerlib_foundation] theorem cluster_lower {B : Matrix (Fin 2) (Fin 2) ℂ}
    {ν₁ ν₂ c μ τ : ℂ} {κ s η Q : ℝ}
    (hB : ∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - B).det = (z - ν₁) * (z - ν₂))
    (hc : ‖c‖ = 1) (h₁ : ‖1 + τ * ν₁ + (τ * ν₁) ^ 2 / 2‖ ≤ 1 - κ)
    (h₂ : ‖1 + τ * ν₂ + (τ * ν₂) ^ 2 / 2‖ ≤ 1 - κ) (hs : 0 < s)
    (hsep : s ≤ ‖(1 + τ * ν₁ + (τ * ν₁) ^ 2 / 2) - (1 + τ * ν₂ + (τ * ν₂) ^ 2 / 2)‖)
    (hQ : ‖τ • B + (τ ^ 2 / 2) • (B * B)‖ ≤ Q) (hη : 0 ≤ η)
    (hsmall : 4 * (η + 2 * Q) * η < κ * s) (hμ : 1 ≤ ‖μ‖) {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    η * ‖w‖ <
      ‖(μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - c • (1 + τ • B + (τ ^ 2 / 2) • (B * B))) *ᵥ w‖ := by
  set X := τ • B + (τ ^ 2 / 2) • (B * B) with hX
  set G := μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - c • (1 + τ • B + (τ ^ 2 / 2) • (B * B)) with hG
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans hQ
  by_contra hcon
  rw [not_lt] at hcon
  have hGX : G = (μ - c) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - c • X := by
    rw [hG, hX, sub_smul, add_assoc, smul_add]; abel
  have hmc : ‖μ - c‖ ≤ η + Q := by
    have e : (μ - c) • w = G *ᵥ w + c • (X *ᵥ w) := by
      rw [hGX, sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec]; abel
    have h1 : ‖μ - c‖ * ‖w‖ ≤ (η + Q) * ‖w‖ := by
      rw [← norm_smul, e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hc, one_mul, add_mul]
      exact add_le_add hcon ((linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_right hQ (norm_nonneg _)))
    exact le_of_mul_le_mul_right h1 hw0
  have hentry : ∀ i j, ‖G i j‖ ≤ η + 2 * Q := fun i j => by
    rw [hGX, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖(μ - c) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ η + Q := by
      rw [norm_mul]
      have : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ 1 := by
        rw [one_apply]; split_ifs <;> simp
      nlinarith [norm_nonneg (μ - c), norm_nonneg ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)]
    have h2 : ‖c * X i j‖ ≤ Q := by
      rw [norm_mul, hc, one_mul]; exact (LTI.entry_le_opNorm X i j).trans hQ
    linarith
  have hdet : ‖G.det‖ ≤ 2 * (η + 2 * Q) * η := by
    have h := BlockAveraging.det_norm_le G w hentry
    have h2 : ‖G.det‖ * ‖w‖ ≤ 2 * (η + 2 * Q) * η * ‖w‖ := by
      calc ‖G.det‖ * ‖w‖ ≤ 2 * (η + 2 * Q) * ‖G *ᵥ w‖ := h
        _ ≤ 2 * (η + 2 * Q) * (η * ‖w‖) := mul_le_mul_of_nonneg_left hcon (by linarith)
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 hw0
  rw [hG, det_quad hB] at hdet
  have hsum : s ≤ ‖μ - c * (1 + τ * ν₁ + (τ * ν₁) ^ 2 / 2)‖ +
      ‖μ - c * (1 + τ * ν₂ + (τ * ν₂) ^ 2 / 2)‖ := by
    refine hsep.trans ?_
    have e : (1 + τ * ν₁ + (τ * ν₁) ^ 2 / 2) - (1 + τ * ν₂ + (τ * ν₂) ^ 2 / 2) =
        c⁻¹ * ((μ - c * (1 + τ * ν₂ + (τ * ν₂) ^ 2 / 2)) -
          (μ - c * (1 + τ * ν₁ + (τ * ν₁) ^ 2 / 2))) := by
      have hc0 : c ≠ 0 := by rw [← norm_ne_zero_iff, hc]; exact one_ne_zero
      field_simp; ring
    rw [e, norm_mul, norm_inv, hc, inv_one, one_mul]
    exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  have hfin : ∀ q : ℂ, ‖q‖ ≤ 1 - κ → ‖μ - c * q‖ ≤ 2 * (2 * (η + 2 * Q) * η) / s → False :=
    fun q hq hd => by
      have h1 : ‖μ‖ ≤ ‖c * q‖ + ‖μ - c * q‖ := by
        have := norm_add_le (c * q) (μ - c * q)
        rwa [add_sub_cancel] at this
      rw [norm_mul, hc, one_mul] at h1
      have h2 : 2 * (2 * (η + 2 * Q) * η) / s < κ := by
        rw [div_lt_iff₀ hs]; linarith
      linarith
  rcases min_le_of_mul_le hs hsum hdet with h | h
  · exact hfin _ h₁ h
  · exact hfin _ h₂ h

/-- **An eigenvalue near a separated root.** If `det(z − P₀) = (z − x₁)(z − x₂)`,
`|x₁ − x₂| ≥ s`, the entries of `x₁ − P₀` are at most `a` and those of `P − P₀` at most `e`
with `4e ≤ s`, then `P` has an eigenvalue `y` with `|x₁ − y| ≤ 4(4ae + 2e²)/s`
(`Averaging.det_add_sub_le`, the trace, `min_le_of_mul_le`). -/
@[tmio T, powerlib_foundation] theorem exists_eig_near_sep {P P₀ : Matrix (Fin 2) (Fin 2) ℂ}
    {x₁ x₂ : ℂ} {a e s : ℝ}
    (h0 : ∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P₀).det = (z - x₁) * (z - x₂))
    (ha : ∀ i j, ‖(x₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P₀) i j‖ ≤ a)
    (he : ∀ i j, ‖(P - P₀) i j‖ ≤ e) (hs : 0 < s) (hsep : s ≤ ‖x₁ - x₂‖) (hse : 4 * e ≤ s) :
    ∃ y : ℂ, (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P).det = 0 ∧
      ‖x₁ - y‖ ≤ 4 * (4 * a * e + 2 * e ^ 2) / s := by
  obtain ⟨y₁, y₂, hy⟩ := exists_roots_two P
  obtain ⟨htP, -⟩ := roots_two_spec hy
  obtain ⟨htP₀, -⟩ := roots_two_spec h0
  have he0 : 0 ≤ e := (norm_nonneg _).trans (he 0 0)
  have hdet : ‖(x₁ - y₁) * (x₁ - y₂)‖ ≤ 4 * a * e + 2 * e ^ 2 := by
    rw [← hy]
    have h := Averaging.det_add_sub_le (x₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P₀) (-(P - P₀)) ha
      (fun i j => by rw [Matrix.neg_apply, norm_neg]; exact he i j)
    rw [h0, sub_self, zero_mul, sub_zero] at h
    rwa [show x₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P₀ + -(P - P₀) =
      x₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P by abel] at h
  have htr : ‖P.trace - P₀.trace‖ ≤ 2 * e := by
    rw [trace_fin_two, trace_fin_two]
    have e1 := he 0 0
    have e2 := he 1 1
    rw [Matrix.sub_apply] at e1 e2
    calc ‖P 0 0 + P 1 1 - (P₀ 0 0 + P₀ 1 1)‖ = ‖(P 0 0 - P₀ 0 0) + (P 1 1 - P₀ 1 1)‖ := by
          congr 1; ring
      _ ≤ ‖P 0 0 - P₀ 0 0‖ + ‖P 1 1 - P₀ 1 1‖ := norm_add_le _ _
      _ ≤ 2 * e := by linarith
  have hsum : s / 2 ≤ ‖x₁ - y₁‖ + ‖x₁ - y₂‖ := by
    have e1 : x₁ - x₂ = (x₁ - y₁) + (x₁ - y₂) + (P.trace - P₀.trace) := by
      rw [htP, htP₀]; ring
    have h1 : ‖x₁ - x₂‖ ≤ ‖x₁ - y₁‖ + ‖x₁ - y₂‖ + 2 * e := by
      rw [e1]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) htr)
    linarith
  have hdy : ∀ y : ℂ, (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P).det = 0 ↔ y = y₁ ∨ y = y₂ :=
    fun y => by rw [hy, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rcases min_le_of_mul_le (by positivity) hsum hdet with h | h
  · refine ⟨y₁, (hdy y₁).2 (Or.inl rfl), h.trans_eq ?_⟩
    field_simp; ring
  · refine ⟨y₂, (hdy y₂).2 (Or.inr rfl), h.trans_eq ?_⟩
    field_simp; ring


/-- The second-order root coefficient of a cluster slow flow `εS₁ + ε²S₂` whose first-order
matrix `S₁` is singular with `tr S₁ ≠ 0` (a tongue tip): `κ₂ = tr S₂ − tr(S₁S₂)/tr S₁`, the
coefficient `l S₂ r/(l r)` of the null vectors of `S₁` (`slow_roots`). -/
def tipCoeff (S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := S₂.trace - (S₁ * S₂).trace / S₁.trace

/-- The sum and product of the roots of `εS₁ + ε²S₂` for a singular `S₁`. -/
@[tmio T, powerlib_foundation] theorem slow_sum_prod {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : S₁.det = 0) (htr : S₁.trace ≠ 0) {ε : ℂ} {ν₁ ν₂ : ℂ}
    (h : ∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (ε • S₁ + ε ^ 2 • S₂)).det =
      (z - ν₁) * (z - ν₂)) :
    ν₁ + ν₂ = ε * S₁.trace + ε ^ 2 * S₂.trace ∧
      ν₁ * ν₂ = ε ^ 3 * (S₁.trace * tipCoeff S₁ S₂) + ε ^ 4 * S₂.det := by
  obtain ⟨ht, hd⟩ := roots_two_spec h
  have hk : S₁.trace * tipCoeff S₁ S₂ = S₁.trace * S₂.trace - (S₁ * S₂).trace := by
    rw [tipCoeff]; field_simp
  refine ⟨?_, ?_⟩
  · rw [← ht, trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  · rw [← hd, hk]
    rw [det_fin_two] at hdet
    rw [det_fin_two, det_fin_two, trace_fin_two, trace_fin_two, trace_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_two]
    linear_combination ε ^ 2 * hdet

/-- One root of the tip slow flow, the small one, given the ordering `|ν₁| ≤ |ν₂|`. -/
@[tmio T, powerlib_foundation] theorem small_root {τ k t2 d2 ν₁ ν₂ : ℂ} {ε a b g t : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : t = ‖τ‖) (ht0 : 0 < t) (ha : ‖t2‖ ≤ a)
    (hb : ‖τ * k‖ + ‖d2‖ ≤ b) (hg : ‖d2 - k * t2‖ ≤ g) (hεa : ε * a ≤ t / 2)
    (hsum : ν₁ + ν₂ = ε * τ + (ε : ℂ) ^ 2 * t2)
    (hprod : ν₁ * ν₂ = (ε : ℂ) ^ 3 * (τ * k) + (ε : ℂ) ^ 4 * d2) (hle : ‖ν₁‖ ≤ ‖ν₂‖) :
    ‖ν₁ - (ε : ℂ) ^ 2 * k‖ ≤ 2 * (g + 16 * b ^ 2 / t ^ 2) / t * ε ^ 3 ∧
      ‖ν₂ - ε * τ‖ ≤ (a + 4 * b / t) * ε ^ 2 := by
  have hεn : ‖(ε : ℂ)‖ = ε := by rw [Complex.norm_real, Real.norm_of_nonneg hε.le]
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hb0 : 0 ≤ b := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hb
  have hg0 : 0 ≤ g := (norm_nonneg _).trans hg
  -- `|ε p| ≥ ε t/2`
  have hp : ε * t / 2 ≤ ‖(ε : ℂ) * τ + (ε : ℂ) ^ 2 * t2‖ := by
    have e : (ε : ℂ) * τ + (ε : ℂ) ^ 2 * t2 = (ε : ℂ) * (τ + ε * t2) := by ring
    rw [e, norm_mul, hεn]
    have h1 : t - ε * a ≤ ‖τ + ε * t2‖ := by
      have := norm_sub_norm_le τ (-(ε * t2))
      rw [sub_neg_eq_add, norm_neg, norm_mul, hεn] at this
      rw [ht]
      nlinarith [norm_nonneg t2]
    nlinarith
  have hν2 : ε * t / 4 ≤ ‖ν₂‖ := by
    have := norm_add_le ν₁ ν₂
    rw [hsum] at this
    linarith
  have hprodn : ‖ν₁‖ * ‖ν₂‖ ≤ ε ^ 3 * b := by
    rw [← norm_mul, hprod]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (_ ^ 3), norm_mul (_ ^ 4), norm_pow, norm_pow, hεn]
    have h4 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε1 (by norm_num)
    nlinarith [norm_nonneg (τ * k), norm_nonneg d2, pow_pos hε 3]
  have hν1 : ‖ν₁‖ ≤ 4 * b / t * ε ^ 2 := by
    have h1 : ‖ν₁‖ * (ε * t / 4) ≤ ε ^ 3 * b :=
      (mul_le_mul_of_nonneg_left hν2 (norm_nonneg _)).trans hprodn
    rw [div_mul_eq_mul_div, le_div_iff₀ ht0]
    nlinarith [norm_nonneg ν₁, pow_pos hε 2]
  constructor
  · have key : (ν₁ - (ε : ℂ) ^ 2 * k) * ((ε : ℂ) * τ + (ε : ℂ) ^ 2 * t2) =
        (ε : ℂ) ^ 4 * (d2 - k * t2) + ν₁ ^ 2 := by
      linear_combination hprod - ν₁ * hsum
    have h1 : ‖ν₁ - (ε : ℂ) ^ 2 * k‖ * (ε * t / 2) ≤ ε ^ 4 * g + (4 * b / t * ε ^ 2) ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans ?_
      rw [← norm_mul, key]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_pow, hεn]; exact mul_le_mul_of_nonneg_left hg (by positivity)
      · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hν1 2
    have e : ε ^ 4 * g + (4 * b / t * ε ^ 2) ^ 2 =
        (2 * (g + 16 * b ^ 2 / t ^ 2) / t * ε ^ 3) * (ε * t / 2) := by
      field_simp; ring
    rw [e] at h1
    exact le_of_mul_le_mul_right h1 (by positivity)
  · have e : ν₂ - ε * τ = (ε : ℂ) ^ 2 * t2 - ν₁ := by linear_combination hsum
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_pow, hεn]
    nlinarith [pow_pos hε 2]

/-- **The roots of the tip slow flow.** If `det S₁ = 0` and `τ = tr S₁ ≠ 0`, the two roots of
`εS₁ + ε²S₂` are `ε²κ₂ + O(ε³)` and `ετ + O(ε²)` (`κ₂ = tipCoeff S₁ S₂`), uniformly for
`0 < ε ≤ ε₀`. -/
@[tmio T, powerlib_foundation] theorem slow_roots {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : S₁.det = 0) (htr : S₁.trace ≠ 0) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ ν₁ ν₂ : ℂ,
      (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        ((ε : ℂ) • S₁ + (ε : ℂ) ^ 2 • S₂)).det = (z - ν₁) * (z - ν₂)) →
      (‖ν₁ - (ε : ℂ) ^ 2 * tipCoeff S₁ S₂‖ ≤ C * ε ^ 3 ∧ ‖ν₂ - ε * S₁.trace‖ ≤ C * ε ^ 2) ∨
      (‖ν₂ - (ε : ℂ) ^ 2 * tipCoeff S₁ S₂‖ ≤ C * ε ^ 3 ∧ ‖ν₁ - ε * S₁.trace‖ ≤ C * ε ^ 2) := by
  set t := ‖S₁.trace‖ with ht
  have ht0 : 0 < t := norm_pos_iff.2 htr
  set a := ‖S₂.trace‖
  set b := ‖S₁.trace * tipCoeff S₁ S₂‖ + ‖S₂.det‖
  set g := ‖S₂.det - tipCoeff S₁ S₂ * S₂.trace‖
  refine ⟨max (2 * (g + 16 * b ^ 2 / t ^ 2) / t) (a + 4 * b / t), min 1 (t / (2 * (a + 1))),
    by positivity, fun ε hε hε0 ν₁ ν₂ h => ?_⟩
  have hε1 : ε ≤ 1 := hε0.trans (min_le_left _ _)
  have hεa : ε * a ≤ t / 2 := by
    have h1 : ε ≤ t / (2 * (a + 1)) := hε0.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [norm_nonneg S₂.trace]
  obtain ⟨hsum, hprod⟩ := slow_sum_prod hdet htr h
  have hC1 := le_max_left (2 * (g + 16 * b ^ 2 / t ^ 2) / t) (a + 4 * b / t)
  have hC2 := le_max_right (2 * (g + 16 * b ^ 2 / t ^ 2) / t) (a + 4 * b / t)
  have hε3 := pow_pos hε 3
  have hε2 := pow_pos hε 2
  rcases le_total ‖ν₁‖ ‖ν₂‖ with hle | hle
  · obtain ⟨h1, h2⟩ := small_root hε hε1 ht ht0 le_rfl le_rfl le_rfl hεa hsum hprod hle
    exact Or.inl ⟨h1.trans (by nlinarith), h2.trans (by nlinarith)⟩
  · obtain ⟨h1, h2⟩ := small_root hε hε1 ht ht0 le_rfl le_rfl le_rfl hεa
      (by rw [add_comm]; exact hsum) (by rw [mul_comm]; exact hprod) hle
    exact Or.inr ⟨h1.trans (by nlinarith), h2.trans (by nlinarith)⟩

/-! ### The diagonal of the second-order coefficient -/

/-- **The diagonal of the secular coefficient** is the sum of the diagonals of the harmonics of
number `0`: the entry `(m, m)` of a harmonic is kept exactly when the harmonic is the mean
(`ω ≠ 0`). -/
@[tmio T, powerlib_foundation] theorem secular_diag {lam : ι → ℂ} {α : Type*} (K : Finset α)
    (f : α → ℤ) (c : α → Matrix ι ι ℂ) {ω : ℝ} (hω : ω ≠ 0) (m : ι) :
    secular lam K f c ω m m = ∑ a ∈ K, if f a = 0 then c a m m else 0 := by
  simp only [secular, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [resCoeff, resPart, of_apply]
  by_cases h : f a = 0
  · have hm : (m, m) ∈ resSet lam (freq f ω a) := mem_resSet.2 (by simp [freq, h])
    simp [hm, h]
  · have hne : (m, m) ∉ resSet lam (freq f ω a) := fun hm => by
      rw [mem_resSet, sub_add_cancel, freq] at hm
      have h1 : ((f a * ω : ℝ) : ℂ) = 0 := (mul_eq_zero.1 hm).resolve_right I_ne_zero
      have h2 : (f a : ℝ) * ω = 0 := by exact_mod_cast h1
      exact h (by exact_mod_cast (mul_eq_zero.1 h2).resolve_right hω)
    simp [hne, h]

omit [DecidableEq ι] in
/-- The kept set of `−ν` is the transpose of that of `ν`. -/
@[tmio T, powerlib_foundation] theorem resSet_neg (lam : ι → ℂ) (ν : ℂ) :
    resSet lam (-ν) = (resSet lam ν).map (Equiv.prodComm ι ι).toEmbedding := by
  ext ⟨i, j⟩
  rw [Finset.mem_map_equiv, mem_resSet]
  change _ ↔ (j, i) ∈ resSet lam ν
  rw [mem_resSet]
  constructor <;> intro h <;> linear_combination -h

/-- The second-order shift of a constant first-order coupling `A'` (a detuning):
`δ(m) = Σ_{λ_k ≠ λ_m} A'_mk A'_km/(λ_m − λ_k)`. -/
def detuneShift (lam : ι → ℂ) (A' : Matrix ι ι ℂ) (m : ι) : ℂ :=
  ∑ k, if lam k = lam m then 0 else A' m k * A' k m / (lam m - lam k)

/-- The modal system of the variational matrix of a forced orbit: `M(t) = A' + (Ã e^{jωt} +
B̃ e^{−jωt})/2` (`A' = L A₀' R` a constant first-order term such as a detuning, `Ã = L A₁ R`,
`B̃ = L Ā₁ R`) and the projected `ε²` term `N(t) = Σ_b e^{jf₂_bωt} n_b`. -/
def pump (lam : ι → ℂ) (A' At Bt : Matrix ι ι ℂ) (ω : ℝ) {β : Type*} (K₂ : Finset β)
    (f₂ : β → ℤ) (n : β → Matrix ι ι ℂ) : Data ι (Fin 3) β :=
  ⟨lam, Finset.univ, ![0, 1, -1], ![A', (1 / 2 : ℂ) • At, (1 / 2 : ℂ) • Bt], K₂, f₂, n, ω⟩

section Pump

variable {β : Type*}

omit [Fintype ι] [DecidableEq ι] in
/-- The first-order term of `pump` is `A'` plus the pump of `SecondOrderShift`. -/
@[tmio T, powerlib_foundation] theorem pump_M (lam : ι → ℂ) (A' At Bt : Matrix ι ι ℂ) (ω : ℝ)
    (K₂ : Finset β) (f₂ : β → ℤ) (n : β → Matrix ι ι ℂ) (t : ℝ) :
    (pump lam A' At Bt ω K₂ f₂ n).M t =
      A' + SecondOrderShift.harmonic ((1 / 2 : ℂ) • At) ((1 / 2 : ℂ) • Bt) ω t := by
  simp only [Data.M, trig, pump, Fin.sum_univ_three, SecondOrderShift.harmonic]
  simp only [cons_val_zero, cons_val_one, cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd,
    tail_cons, head_cons]
  have e1 : (((-1 : ℤ) : ℝ) * ω * t : ℝ) = -(ω * t) := by push_cast; ring
  rw [e1]
  push_cast
  simp only [zero_mul, Complex.exp_zero, one_smul, one_mul, neg_mul]
  abel

/-- **The true second-order coefficient on the diagonal.** For the modal system `pump` and
`ω ≠ 0`: `N̂_mm = s₂(m) + δ(m) + N̄_mm`, with `s₂` the shift of `SecondOrderShift` on the canonical
resonance set (`frame.py`'s `A₁` part), `δ = detuneShift` the shift of the constant coupling and
`N̄_mm = Σ_{f₂_b = 0} (n_b)_mm` the mean of the projected `ε²` term (`secular_diag`,
`SecondOrderShift.meanSecond_diag`). -/
@[tmio T, powerlib_foundation] theorem pump_Nhat_diag (lam : ι → ℂ) (A' At Bt : Matrix ι ι ℂ)
    {ω : ℝ} (hω : ω ≠ 0) (K₂ : Finset β) (f₂ : β → ℤ) (n : β → Matrix ι ι ℂ) (m : ι) :
    (pump lam A' At Bt ω K₂ f₂ n).Nhat m m =
      SecondOrderShift.s2 lam At Bt ω (resSet lam ((ω : ℂ) * I)) m + detuneShift lam A' m +
        ∑ b ∈ K₂, if f₂ b = 0 then n b m m else 0 := by
  set d := pump lam A' At Bt ω K₂ f₂ n
  set res := resSet lam ((ω : ℂ) * I)
  have hf1 : freq d.f d.ω 1 = (ω : ℂ) * I := by simp [freq, d, pump]
  have hf2 : freq d.f d.ω 2 = -((ω : ℂ) * I) := by simp [freq, d, pump]
  have hf0 : freq d.f d.ω 0 = 0 := by simp [freq, d, pump]
  have hG1 : genCoeff d.lam d.f d.m d.ω 1 = SecondOrderShift.genP lam At ω res := by
    rw [SecondOrderShift.genP_eq, genCoeff, hf1]; rfl
  have hG2 : genCoeff d.lam d.f d.m d.ω 2 = SecondOrderShift.genM lam Bt ω res := by
    rw [SecondOrderShift.genM_eq, genCoeff, hf2, resSet_neg]; rfl
  have hR1 : resCoeff d.lam d.f d.m d.ω 1 = SecondOrderShift.resP At res := by
    rw [SecondOrderShift.resP_eq, resCoeff, hf1]; rfl
  have hR2 : resCoeff d.lam d.f d.m d.ω 2 = SecondOrderShift.resM Bt res := by
    rw [SecondOrderShift.resM_eq, resCoeff, hf2, resSet_neg]; rfl
  have hS : ∀ i j, (i, j) ∈ resSet lam 0 ↔ lam j = lam i := fun i j => by
    rw [mem_resSet]; constructor <;> intro h <;> linear_combination h
  have h00 : d.n₂ (Sum.inl (0, 0)) m m = detuneShift lam A' m := by
    have hl : d.lam = lam := rfl
    have hm : d.m 0 = A' := rfl
    simp only [Data.n₂, Sum.elim_inl, Matrix.sub_apply, mul_apply, ← Finset.sum_sub_distrib,
      detuneShift, genCoeff, resCoeff, hf0, hl, hm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [gen, resPart, of_apply, hS]
    by_cases h : lam k = lam m
    · simp [h]
    · have h' : lam m ≠ lam k := Ne.symm h
      simp only [h, h', ite_false, mul_zero, sub_zero]
      rw [show (0 : ℂ) - lam k + lam m = lam m - lam k by ring]
      ring
  have h12 : d.n₂ (Sum.inl (1, 2)) m m + d.n₂ (Sum.inl (2, 1)) m m =
      SecondOrderShift.meanSecond lam At Bt ω res m m := by
    simp only [Data.n₂, Sum.elim_inl, hG1, hG2, hR1, hR2, SecondOrderShift.meanSecond,
      Matrix.sub_apply, Matrix.add_apply]
    have hm1 : d.m 1 = (1 / 2 : ℂ) • At := rfl
    have hm2 : d.m 2 = (1 / 2 : ℂ) • Bt := rfl
    rw [hm1, hm2]
    ring
  have hK : d.K = Finset.univ := rfl
  have hK₂ : d.K₂ = K₂ := rfl
  have hf : d.f = ![0, 1, -1] := rfl
  have hf₂ : d.f₂ = f₂ := rfl
  have hn : ∀ b, d.n₂ (Sum.inr b) = n b := fun b => rfl
  rw [Data.Nhat, secular_diag _ _ _ (show d.ω ≠ 0 from hω), Data.idx₂, Finset.sum_disjSum,
    Finset.sum_product, ← SecondOrderShift.meanSecond_diag, ← h12, ← h00]
  simp only [hK, hK₂, Fin.sum_univ_three, Data.f₂', Sum.elim_inl, Sum.elim_inr, hf, hf₂, hn]
  norm_num
  ring

/-- **Mathieu type: `N̂_mm = s₂(m)`.** With no constant first-order coupling and no `ε²` term (a
variational matrix exactly `A₀ + ε Re{A₁ e^{jωt}}`, as for a field `A(u) x + b(u)` with `A` affine
in the input), the diagonal of the second-order coefficient is the shift `s₂` of `frame.py`. -/
@[tmio T, powerlib_foundation] theorem pump_Nhat_diag_mathieu (lam : ι → ℂ)
    (At Bt : Matrix ι ι ℂ) {ω : ℝ} (hω : ω ≠ 0) (f₂ : β → ℤ) (n : β → Matrix ι ι ℂ) (m : ι) :
    (pump lam 0 At Bt ω ∅ f₂ n).Nhat m m =
      SecondOrderShift.s2 lam At Bt ω (resSet lam ((ω : ℂ) * I)) m := by
  rw [pump_Nhat_diag _ _ _ _ hω]
  simp [detuneShift]

end Pump

/-! ### The tongue tip -/

/-- **Root estimates at a tongue tip.** If `‖ν₁ − ε²κ₂‖ ≤ Cε³`, `‖ν₂ − ετ‖ ≤ Cε²`, `0 < ε ≤ 1`
and `ε(|κ₂| + 2C) ≤ |τ|/2`, then `|Re ν₁ − ε² Re κ₂| ≤ Cε³`, `Re ν₂ ≤ ε Re τ + Cε²` and the
roots are `|τ|ε/2` apart. -/
@[tmio T, powerlib_foundation] theorem tip_est {κ₂ τ ν₁ ν₂ : ℂ} {ε C : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hC : 0 ≤ C) (h₁ : ‖ν₁ - (ε : ℂ) ^ 2 * κ₂‖ ≤ C * ε ^ 3)
    (h₂ : ‖ν₂ - ε * τ‖ ≤ C * ε ^ 2) (hsep : ε * (‖κ₂‖ + 2 * C) ≤ ‖τ‖ / 2) :
    |ν₁.re - ε ^ 2 * κ₂.re| ≤ C * ε ^ 3 ∧ ν₂.re ≤ ε * τ.re + C * ε ^ 2 ∧
      ‖τ‖ / 2 * ε ≤ ‖ν₁ - ν₂‖ := by
  have e1 : ν₁.re - ε ^ 2 * κ₂.re = (ν₁ - (ε : ℂ) ^ 2 * κ₂).re := by
    rw [Complex.sub_re, show (ε : ℂ) ^ 2 = ((ε ^ 2 : ℝ) : ℂ) by push_cast; ring,
      re_ofReal_mul]
  have e2 : ν₂.re - ε * τ.re = (ν₂ - ε * τ).re := by rw [Complex.sub_re, re_ofReal_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact (Complex.abs_re_le_norm _).trans h₁
  · have := (Complex.re_le_norm _).trans h₂
    rw [← e2] at this
    linarith
  · have e3 : (ε : ℂ) * τ = (ν₁ - (ε : ℂ) ^ 2 * κ₂) + (ε : ℂ) ^ 2 * κ₂ - (ν₁ - ν₂) -
        (ν₂ - ε * τ) := by ring
    have h3 : ε * ‖τ‖ ≤ C * ε ^ 3 + ε ^ 2 * ‖κ₂‖ + ‖ν₁ - ν₂‖ + C * ε ^ 2 := by
      have := norm_sub_le ((ν₁ - (ε : ℂ) ^ 2 * κ₂) + (ε : ℂ) ^ 2 * κ₂ - (ν₁ - ν₂))
        (ν₂ - ε * τ)
      have h4 := norm_sub_le ((ν₁ - (ε : ℂ) ^ 2 * κ₂) + (ε : ℂ) ^ 2 * κ₂) (ν₁ - ν₂)
      have h5 := norm_add_le (ν₁ - (ε : ℂ) ^ 2 * κ₂) ((ε : ℂ) ^ 2 * κ₂)
      rw [← e3, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le] at this
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le] at h5
      linarith
    have h6 : C * ε ^ 3 ≤ C * ε ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le hε1 (by norm_num)) hC
    have h7 := mul_le_mul_of_nonneg_left hsep hε.le
    linarith

/-- **The tip roots contract.** If `det S₁ = 0`, `Re tr S₁ < 0` and `Re κ₂ < 0`
(`κ₂ = tipCoeff S₁ S₂`), then for all small `ε > 0` both roots of `εS₁ + ε²S₂` have real part
`≤ ε² Re κ₂/2` and are `|tr S₁|ε/2` apart (`slow_roots`, `tip_est`). -/
@[tmio T, powerlib_foundation] theorem tip_roots_neg {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : S₁.det = 0) (htr : S₁.trace.re < 0) (hκ : (tipCoeff S₁ S₂).re < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ ν₁ ν₂ : ℂ,
      (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - ((ε : ℂ) • S₁ + (ε : ℂ) ^ 2 • S₂)).det =
        (z - ν₁) * (z - ν₂)) →
      ν₁.re ≤ -(-(tipCoeff S₁ S₂).re / 2 * ε ^ 2) ∧ ν₂.re ≤ -(-(tipCoeff S₁ S₂).re / 2 * ε ^ 2) ∧
        ‖S₁.trace‖ / 2 * ε ≤ ‖ν₁ - ν₂‖ := by
  have hτ : S₁.trace ≠ 0 := fun h => by rw [h, Complex.zero_re] at htr; exact lt_irrefl 0 htr
  obtain ⟨C, ε₀, hε₀, h⟩ := slow_roots hdet hτ
  set κ₂ := tipCoeff S₁ S₂
  set τ := S₁.trace
  have hk : 0 < -κ₂.re := by linarith
  have hr : 0 < -τ.re := by linarith
  have hC0 : 0 ≤ |C| := abs_nonneg C
  filter_upwards [Ioc_mem_nhdsGT hε₀, Ioo_mem_nhdsGT one_pos,
    Ioo_mem_nhdsGT (show (0 : ℝ) < -κ₂.re / (2 * |C| + 1) from div_pos hk (by positivity)),
    Ioo_mem_nhdsGT (show (0 : ℝ) < -τ.re / (|C| - κ₂.re + 1) from div_pos hr (by linarith)),
    Ioo_mem_nhdsGT (show (0 : ℝ) < ‖τ‖ / (2 * (‖κ₂‖ + 2 * |C|) + 1) by
      have := norm_pos_iff.2 hτ; positivity)]
    with ε ⟨hε0, hεe⟩ ⟨_, hε1⟩ ⟨_, hεk⟩ ⟨_, hεr⟩ ⟨_, hεs⟩
  intro ν₁ ν₂ hν
  rw [lt_div_iff₀ (by positivity)] at hεk hεs
  rw [lt_div_iff₀ (by linarith)] at hεr
  have hsep : ε * (‖κ₂‖ + 2 * |C|) ≤ ‖τ‖ / 2 := by linarith
  have hCa : ∀ x : ℝ, 0 ≤ x → C * x ≤ |C| * x := fun x hx =>
    mul_le_mul_of_nonneg_right (le_abs_self C) hx
  have hk3 := mul_le_mul_of_nonneg_right hεk.le (sq_nonneg ε)
  have hr2 := mul_le_mul_of_nonneg_right hεr.le hε0.le
  have hsmall : ∀ x y : ℂ, ‖x - (ε : ℂ) ^ 2 * κ₂‖ ≤ C * ε ^ 3 → ‖y - ε * τ‖ ≤ C * ε ^ 2 →
      x.re ≤ -(-κ₂.re / 2 * ε ^ 2) ∧ y.re ≤ -(-κ₂.re / 2 * ε ^ 2) ∧
        ‖τ‖ / 2 * ε ≤ ‖x - y‖ := fun x y h₁ h₂ => by
    obtain ⟨e1, e2, e3⟩ := tip_est hε0 hε1.le hC0 (h₁.trans (hCa _ (by positivity)))
      (h₂.trans (hCa _ (by positivity))) hsep
    have := (abs_le.1 e1).2
    refine ⟨by nlinarith, by nlinarith, e3⟩
  rcases h ε hε0 hεe ν₁ ν₂ hν with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact hsmall ν₁ ν₂ h₁ h₂
  · obtain ⟨e1, e2, e3⟩ := hsmall ν₂ ν₁ h₁ h₂
    exact ⟨e2, e1, by rwa [norm_sub_rev]⟩

/-- **A tip root grows.** If `det S₁ = 0`, `tr S₁ ≠ 0` and `Re κ₂ > 0`, then for all small
`ε > 0` the slow flow `εS₁ + ε²S₂` has a root with real part `≥ ε² Re κ₂/2`, `|tr S₁|ε/2` from
the other root (`slow_roots`, `tip_est`). -/
@[tmio T, powerlib_foundation] theorem tip_roots_pos {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : S₁.det = 0) (htr : S₁.trace ≠ 0) (hκ : 0 < (tipCoeff S₁ S₂).re) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∃ ν₁ ν₂ : ℂ,
      (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - ((ε : ℂ) • S₁ + (ε : ℂ) ^ 2 • S₂)).det =
        (z - ν₁) * (z - ν₂)) ∧
      (tipCoeff S₁ S₂).re / 2 * ε ^ 2 ≤ ν₁.re ∧ ‖S₁.trace‖ / 2 * ε ≤ ‖ν₁ - ν₂‖ := by
  obtain ⟨C, ε₀, hε₀, h⟩ := slow_roots hdet htr
  set κ₂ := tipCoeff S₁ S₂
  set τ := S₁.trace
  have hC0 : 0 ≤ |C| := abs_nonneg C
  filter_upwards [Ioc_mem_nhdsGT hε₀, Ioo_mem_nhdsGT one_pos,
    Ioo_mem_nhdsGT (show (0 : ℝ) < κ₂.re / (2 * |C| + 1) by positivity),
    Ioo_mem_nhdsGT (show (0 : ℝ) < ‖τ‖ / (2 * (‖κ₂‖ + 2 * |C|) + 1) by
      have := norm_pos_iff.2 htr; positivity)]
    with ε ⟨hε0, hεe⟩ ⟨_, hε1⟩ ⟨_, hεk⟩ ⟨_, hεs⟩
  rw [lt_div_iff₀ (by positivity)] at hεk hεs
  have hsep : ε * (‖κ₂‖ + 2 * |C|) ≤ ‖τ‖ / 2 := by linarith
  have hCa : ∀ x : ℝ, 0 ≤ x → C * x ≤ |C| * x := fun x hx =>
    mul_le_mul_of_nonneg_right (le_abs_self C) hx
  have hk3 := mul_le_mul_of_nonneg_right hεk.le (sq_nonneg ε)
  have hbig : ∀ x y : ℂ, ‖x - (ε : ℂ) ^ 2 * κ₂‖ ≤ C * ε ^ 3 → ‖y - ε * τ‖ ≤ C * ε ^ 2 →
      κ₂.re / 2 * ε ^ 2 ≤ x.re ∧ ‖τ‖ / 2 * ε ≤ ‖x - y‖ := fun x y h₁ h₂ => by
    obtain ⟨e1, -, e3⟩ := tip_est hε0 hε1.le hC0 (h₁.trans (hCa _ (by positivity)))
      (h₂.trans (hCa _ (by positivity))) hsep
    have := (abs_le.1 e1).1
    exact ⟨by nlinarith, e3⟩
  obtain ⟨y₁, y₂, hy⟩ := exists_roots_two ((ε : ℂ) • S₁ + (ε : ℂ) ^ 2 • S₂)
  rcases h ε hε0 hεe y₁ y₂ hy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨y₁, y₂, hy, hbig y₁ y₂ h₁ h₂⟩
  · exact ⟨y₂, y₁, fun z => by rw [hy, mul_comm], hbig y₂ y₁ h₁ h₂⟩

/-- **The tip coefficient of the standard tip.** For `S₁ = [[−G/2, g/2], [ḡ/2, −G/2]]` with
`|g| = G > 0` (the principal-resonance cluster at the first-order tip, damping `εG/2`, pump
`εg/2`): `det S₁ = 0`, `tr S₁ = −G` and
`κ₂ = (S₂₀₀ + S₂₁₁)/2 + (g S₂₁₀ + ḡ S₂₀₁)/(2G)`. -/
@[tmio T, powerlib_foundation] theorem tipCoeff_std {G : ℝ} {g : ℂ} (hG : 0 < G) (hg : ‖g‖ = G)
    (S₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    (!![-(G / 2 : ℂ), g / 2; starRingEnd ℂ g / 2, -(G / 2 : ℂ)]).det = 0 ∧
      (!![-(G / 2 : ℂ), g / 2; starRingEnd ℂ g / 2, -(G / 2 : ℂ)]).trace = -G ∧
      tipCoeff !![-(G / 2 : ℂ), g / 2; starRingEnd ℂ g / 2, -(G / 2 : ℂ)] S₂ =
        (S₂ 0 0 + S₂ 1 1) / 2 + (g * S₂ 1 0 + starRingEnd ℂ g * S₂ 0 1) / (2 * G) := by
  have hG' : (G : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  have hgg : g * starRingEnd ℂ g = (G : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hg]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [det_fin_two_of]; linear_combination (-1 / 4 : ℂ) * hgg
  · rw [trace_fin_two_of]; ring
  · rw [tipCoeff, trace_fin_two_of, trace_fin_two, trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    field_simp
    ring

/-! ### Norm estimates for the second-order monodromy -/

section Estimates

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- A diagonal action with every `|e_i| ≤ 1` does not increase the norm. -/
@[tmio T, powerlib_foundation] theorem norm_diagonal_mulVec_le {e : ι → ℂ}
    (he : ∀ i, ‖e i‖ ≤ 1) (u : ι → ℂ) : ‖diagonal e *ᵥ u‖ ≤ ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i => ?_
  rw [mulVec_diagonal, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (he i)).trans (norm_le_pi_norm u i)

/-- A diagonal shift with every `|μ − e_i| ≥ δ ≥ 0`: `δ‖w‖ ≤ ‖(μ − diag e) w‖` (sup norm). -/
@[tmio T, powerlib_foundation] theorem diag_lower {e : ι → ℂ} {μ : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ i, δ ≤ ‖μ - e i‖) (w : ι → ℂ) :
    δ * ‖w‖ ≤ ‖(μ • (1 : Matrix ι ι ℂ) - diagonal e) *ᵥ w‖ := by
  have hz : ∀ i, δ * ‖w i‖ ≤ ‖(μ • (1 : Matrix ι ι ℂ) - diagonal e) *ᵥ w‖ := fun i => by
    refine le_trans ?_ (norm_le_pi_norm _ i)
    rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, mulVec_diagonal,
      smul_eq_mul, ← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (he i) (norm_nonneg _)
  rcases hδ.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; exact norm_nonneg _
  · rw [mul_comm, ← le_div_iff₀ hpos]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [le_div_iff₀ hpos, mul_comm]
    exact hz i

/-- **The non-critical block outside the unit circle.** If `|e_i| ≤ 1 − δ`, `0 ≤ δ`,
`‖X‖ ≤ Q` and `|μ| ≥ 1`: `‖(μ − diag(e)(I + X)) w‖ ≥ (δ − Q)‖w‖`. -/
@[tmio T, powerlib_foundation] theorem rest_lower {e : ι → ℂ} {δ Q : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ i, ‖e i‖ ≤ 1 - δ) {X : Matrix ι ι ℂ} (hX : ‖X‖ ≤ Q) {μ : ℂ} (hμ : 1 ≤ ‖μ‖)
    (w : ι → ℂ) :
    (δ - Q) * ‖w‖ ≤ ‖(μ • (1 : Matrix ι ι ℂ) - diagonal e * (1 + X)) *ᵥ w‖ := by
  have e1 : (μ • (1 : Matrix ι ι ℂ) - diagonal e * (1 + X)) *ᵥ w =
      (μ • (1 : Matrix ι ι ℂ) - diagonal e) *ᵥ w - diagonal e *ᵥ (X *ᵥ w) := by
    rw [Matrix.mul_add, Matrix.mul_one, sub_mulVec, sub_mulVec, add_mulVec, mulVec_mulVec]
    abel
  have h1 : δ * ‖w‖ ≤ ‖(μ • (1 : Matrix ι ι ℂ) - diagonal e) *ᵥ w‖ :=
    diag_lower hδ (fun i => by linarith [norm_sub_norm_le μ (e i), he i]) w
  have h2 : ‖diagonal e *ᵥ (X *ᵥ w)‖ ≤ Q * ‖w‖ :=
    (norm_diagonal_mulVec_le (fun i => (he i).trans (by linarith)) _).trans
      ((linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right hX (norm_nonneg _)))
  rw [e1]
  have := norm_sub_norm_le ((μ • (1 : Matrix ι ι ℂ) - diagonal e) *ᵥ w)
    (diagonal e *ᵥ (X *ᵥ w))
  nlinarith

/-- A matrix within `1/2` of `I` is invertible: `A A⁻¹ = I`, `A⁻¹ A = I`, `‖A⁻¹‖ ≤ 2`, and
`‖z‖ ≤ 2‖A z‖`. -/
@[tmio T, powerlib_foundation] theorem near_one {A : Matrix ι ι ℂ} (hA : ‖A - 1‖ ≤ 1 / 2) :
    (∀ z, ‖z‖ ≤ 2 * ‖A *ᵥ z‖) ∧ A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 ∧ ‖A⁻¹‖ ≤ 2 := by
  have hz : ∀ z, ‖z‖ ≤ 2 * ‖A *ᵥ z‖ := fun z => by
    have e : z = A *ᵥ z - (A - 1) *ᵥ z := by rw [sub_mulVec, one_mulVec]; abel
    have h1 : ‖(A - 1) *ᵥ z‖ ≤ ‖z‖ / 2 :=
      (linfty_opNorm_mulVec _ _).trans (by nlinarith [norm_nonneg z])
    have h2 := norm_sub_le (A *ᵥ z) ((A - 1) *ᵥ z)
    rw [← e] at h2
    linarith
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have := hz v
    rw [hAv, norm_zero, mul_zero] at this
    exact hv (norm_le_zero_iff.1 this)
  have h1 : A * A⁻¹ = 1 := mul_nonsing_inv A hdet
  refine ⟨hz, h1, nonsing_inv_mul A hdet, ?_⟩
  refine BlockAveraging.opNorm_le_of_mulVec (by norm_num) fun v => ?_
  have := hz (A⁻¹ *ᵥ v)
  rwa [mulVec_mulVec, h1, one_mulVec] at this

omit [Fintype ι] [DecidableEq ι] in
/-- `‖τB + (τ²/2)B²‖ ≤ |τ|‖B‖ + |τ|²‖B‖²/2`. -/
@[tmio T, powerlib_foundation] theorem norm_quadPart_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℂ) (τ : ℂ) :
    ‖τ • B + (τ ^ 2 / 2) • (B * B)‖ ≤ ‖τ‖ * ‖B‖ + ‖τ‖ ^ 2 * ‖B‖ ^ 2 / 2 := by
  refine (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) ?_)
  rw [norm_smul, norm_div, norm_pow, Complex.norm_two]
  have := norm_mul_le B B
  nlinarith [norm_nonneg τ, pow_nonneg (norm_nonneg τ) 2]

omit [Fintype ι] [DecidableEq ι] in
/-- `‖TB + (T²/2)B²‖ ≤ ε(Tb + T²b²/2)` for `‖B‖ ≤ εb`, `0 ≤ ε ≤ 1`, `0 ≤ T`. -/
@[tmio T, powerlib_foundation] theorem norm_quadPart_eps {κ : Type*} [Fintype κ]
    [DecidableEq κ] {B : Matrix κ κ ℂ} {T ε b : ℝ} (hT : 0 ≤ T) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hB : ‖B‖ ≤ ε * b) :
    ‖(T : ℂ) • B + ((T : ℂ) ^ 2 / 2) • (B * B)‖ ≤ ε * (T * b + T ^ 2 * b ^ 2 / 2) := by
  have hTn : ‖(T : ℂ)‖ = T := by rw [Complex.norm_real, Real.norm_of_nonneg hT]
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  calc _ ≤ ‖(T : ℂ)‖ * ‖B‖ + ‖(T : ℂ)‖ ^ 2 * ‖B‖ ^ 2 / 2 := norm_quadPart_le B _
    _ ≤ T * (ε * b) + T ^ 2 * (ε * b) ^ 2 / 2 := by rw [hTn]; gcongr
    _ = T * b * ε + ε ^ 2 * (T ^ 2 * b ^ 2 / 2) := by ring
    _ ≤ T * b * ε + ε * (T ^ 2 * b ^ 2 / 2) := by gcongr
    _ = ε * (T * b + T ^ 2 * b ^ 2 / 2) := by ring

omit [Fintype ι] [DecidableEq ι] in
/-- An eigenvalue of `B` is at most `‖B‖`: a root of `det(z − B)` has `|ν| ≤ ‖B‖`. -/
@[tmio T, powerlib_foundation] theorem norm_root_le {B : Matrix (Fin 2) (Fin 2) ℂ} {ν₁ ν₂ : ℂ}
    (h : ∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - B).det = (z - ν₁) * (z - ν₂)) :
    ‖ν₁‖ ≤ ‖B‖ ∧ ‖ν₂‖ ≤ ‖B‖ := by
  have key : ∀ ν : ℂ, (ν • (1 : Matrix (Fin 2) (Fin 2) ℂ) - B).det = 0 → ‖ν‖ ≤ ‖B‖ :=
    fun ν hν => by
      obtain ⟨v, hv, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hν
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hBv
      have h1 := linfty_opNorm_mulVec B v
      rw [← hBv, norm_smul] at h1
      exact le_of_mul_le_mul_right h1 (norm_pos_iff.2 hv)
  exact ⟨key ν₁ (by rw [h, sub_self, zero_mul]), key ν₂ (by rw [h, sub_self, mul_zero])⟩

/-- The pseudo-eigenvector of the approximate monodromy: an eigenvector `X(T) v = μ v` gives
`w = C₀⁻¹ v ≠ 0` with `‖(μ − e^{TΛ} p(T)) w‖ ≤ 2 K_m ε³ ‖w‖` (`monodromy_second`, `near_one`). -/
@[tmio T, powerlib_foundation] theorem pseudo_eig {X D C₀ : Matrix ι ι ℂ} {η : ℝ}
    (hC : ‖C₀ - 1‖ ≤ 1 / 2) (hX : ‖X * C₀ - C₀ * D‖ ≤ η) {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (hμv : X *ᵥ v = μ • v) :
    ∃ w : ι → ℂ, w ≠ 0 ∧ C₀ *ᵥ w = v ∧ ‖(μ • (1 : Matrix ι ι ℂ) - D) *ᵥ w‖ ≤ 2 * η * ‖w‖ := by
  obtain ⟨hz, h1, -, -⟩ := near_one hC
  refine ⟨C₀⁻¹ *ᵥ v, fun h0 => hv ?_, by rw [mulVec_mulVec, h1, one_mulVec], ?_⟩
  · rw [← one_mulVec v, ← h1, ← mulVec_mulVec, h0, mulVec_zero]
  · set w := C₀⁻¹ *ᵥ v
    have hw : C₀ *ᵥ w = v := by rw [mulVec_mulVec, h1, one_mulVec]
    have e : C₀ *ᵥ ((μ • (1 : Matrix ι ι ℂ) - D) *ᵥ w) = (X * C₀ - C₀ * D) *ᵥ w := by
      rw [mulVec_mulVec, Matrix.mul_sub, sub_mulVec, sub_mulVec]
      congr 1
      rw [mul_smul_comm, Matrix.mul_one, smul_mulVec, hw, ← mulVec_mulVec, hw, hμv]
    refine (hz _).trans ?_
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right hX (norm_nonneg _))) zero_le_two

omit [DecidableEq Z] in
/-- The blocks of a vector on `Fin 2 ⊕ Z` are no larger than the vector (sup norm). -/
@[tmio T, powerlib_foundation] theorem norm_comp_le (w : Fin 2 ⊕ Z → ℂ) :
    ‖w ∘ Sum.inl‖ ≤ ‖w‖ ∧ ‖w ∘ Sum.inr‖ ≤ ‖w‖ :=
  ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i => norm_le_pi_norm w (Sum.inl i),
    (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun z => norm_le_pi_norm w (Sum.inr z)⟩

omit [DecidableEq Z] in
/-- The sup norm of a vector on `Fin 2 ⊕ Z` is that of one of its two blocks. -/
@[tmio T, powerlib_foundation] theorem norm_le_blocks (w : Fin 2 ⊕ Z → ℂ) :
    ‖w‖ ≤ ‖w ∘ Sum.inl‖ ∨ ‖w‖ ≤ ‖w ∘ Sum.inr‖ := by
  by_contra h
  push Not at h
  have : ‖w‖ ≤ max ‖w ∘ Sum.inl‖ ‖w ∘ Sum.inr‖ := by
    refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun x => ?_
    rcases x with i | z
    · exact le_max_of_le_left (norm_le_pi_norm (w ∘ Sum.inl) i)
    · exact le_max_of_le_right (norm_le_pi_norm (w ∘ Sum.inr) z)
  rcases le_total ‖w ∘ Sum.inl‖ ‖w ∘ Sum.inr‖ with h' | h'
  · rw [max_eq_right h'] at this; linarith [h.2]
  · rw [max_eq_left h'] at this; linarith [h.1]

/-- **The contracting cluster at scale `ε`.** If `‖B‖ ≤ εb` and the roots of `B` have real parts
`≤ −κε²` and are `sε` apart, then `‖(μ − c q(TB)) w‖ > 2Kε³‖w‖` for `|μ| ≥ 1`, `|c| = 1`, once
`ε < 1/(2Tb + 1)`, `ε < 2κ/(T³b⁴ + 1)` and `ε < T²κs/(128K(K + q₀) + 1)`,
`q₀ = Tb + T²b²/2` (`cluster_lower`, `norm_quad_le`, `norm_quad_sub_ge`). -/
@[tmio T, powerlib_foundation] theorem cluster_lower_eps {B : Matrix (Fin 2) (Fin 2) ℂ}
    {c μ : ℂ} {T ε κ s b K : ℝ} (hT : 0 < T) (hε : 0 < ε) (hε1 : ε < 1)
    (hs : 0 < s) (hb : 0 ≤ b) (hK : 0 ≤ K) (hB : ‖B‖ ≤ ε * b)
    (hroots : ∀ ν₁ ν₂ : ℂ, (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - B).det =
      (z - ν₁) * (z - ν₂)) → ν₁.re ≤ -(κ * ε ^ 2) ∧ ν₂.re ≤ -(κ * ε ^ 2) ∧ s * ε ≤ ‖ν₁ - ν₂‖)
    (hεT : ε < 1 / (2 * T * b + 1)) (hε4 : ε < 2 * κ / (T ^ 3 * b ^ 4 + 1))
    (hε5 : ε < T ^ 2 * κ * s / (128 * K * (K + (T * b + T ^ 2 * b ^ 2 / 2)) + 1))
    (hc : ‖c‖ = 1) (hμ : 1 ≤ ‖μ‖) {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    2 * (K * ε ^ 3) * ‖w‖ <
      ‖(μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        c • (1 + (T : ℂ) • B + ((T : ℂ) ^ 2 / 2) • (B * B))) *ᵥ w‖ := by
  set q₀ := T * b + T ^ 2 * b ^ 2 / 2 with hq₀
  have hq₀0 : 0 ≤ q₀ := by positivity
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hε3 : ε ^ 3 ≤ ε := by nlinarith [pow_nonneg hε.le 2]
  have hTn : ‖(T : ℂ)‖ = T := by rw [Complex.norm_real, Real.norm_of_nonneg hT.le]
  have hQ : ‖(T : ℂ) • B + ((T : ℂ) ^ 2 / 2) • (B * B)‖ ≤ ε * q₀ :=
    norm_quadPart_eps hT.le hε.le hε1.le hB
  obtain ⟨ν₁, ν₂, hν⟩ := exists_roots_two B
  obtain ⟨hre₁, hre₂, hsep⟩ := hroots ν₁ ν₂ hν
  obtain ⟨hn₁, hn₂⟩ := norm_root_le hν
  have hTb : T * (ε * b) ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hεT
    nlinarith
  have hsm : ∀ ν : ℂ, ‖ν‖ ≤ ε * b → ‖(T : ℂ) * ν‖ ≤ 1 / 2 := fun ν hn => by
    rw [norm_mul, hTn]
    exact (mul_le_mul_of_nonneg_left hn hT.le).trans hTb
  have h4 : T ^ 4 * (ε * b) ^ 4 ≤ 2 * (T * (κ * ε ^ 2)) := by
    rw [lt_div_iff₀ (by positivity)] at hε4
    have h5 : T ^ 3 * b ^ 4 * ε ^ 2 ≤ 2 * κ := by
      have : T ^ 3 * b ^ 4 * ε ^ 2 ≤ T ^ 3 * b ^ 4 * ε :=
        mul_le_mul_of_nonneg_left hε2 (by positivity)
      nlinarith [pow_nonneg hT.le 3, pow_nonneg hb 4]
    have e4 : T ^ 4 * (ε * b) ^ 4 = T * ε ^ 2 * (T ^ 3 * b ^ 4 * ε ^ 2) := by ring
    rw [e4]
    have := mul_le_mul_of_nonneg_left h5 (mul_pos hT (pow_pos hε 2)).le
    linarith
  have hz : ∀ ν : ℂ, ‖ν‖ ≤ ε * b → ν.re ≤ -(κ * ε ^ 2) →
      ‖1 + (T : ℂ) * ν + ((T : ℂ) * ν) ^ 2 / 2‖ ≤ 1 - T * κ * ε ^ 2 / 4 := fun ν hn hre => by
    have h := norm_quad_le (z := (T : ℂ) * ν) (a := T * (κ * ε ^ 2)) ?_ (hsm ν hn) ?_
    · linarith
    · rw [re_ofReal_mul]
      have := mul_le_mul_of_nonneg_left hre hT.le
      linarith
    · rw [norm_mul, hTn, mul_pow]
      have : ‖ν‖ ^ 4 ≤ (ε * b) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hn 4
      have := mul_le_mul_of_nonneg_left this (pow_nonneg hT.le 4)
      linarith
  have hsep' : T * s * ε / 2 ≤ ‖(1 + (T : ℂ) * ν₁ + ((T : ℂ) * ν₁) ^ 2 / 2) -
      (1 + (T : ℂ) * ν₂ + ((T : ℂ) * ν₂) ^ 2 / 2)‖ := by
    refine le_trans ?_ (norm_quad_sub_ge (hsm ν₁ (hn₁.trans hB)) (hsm ν₂ (hn₂.trans hB)))
    rw [← mul_sub, norm_mul, hTn]
    have := mul_le_mul_of_nonneg_left hsep hT.le
    linarith
  set η := 2 * (K * ε ^ 3) with hη
  have hη0 : 0 ≤ η := by positivity
  have hcond : 4 * (η + 2 * (ε * q₀)) * η < T * κ * ε ^ 2 / 4 * (T * s * ε / 2) := by
    rw [lt_div_iff₀ (by positivity)] at hε5
    have hKε : K * ε ^ 3 ≤ K * ε := mul_le_mul_of_nonneg_left hε3 hK
    have e1 : 4 * (η + 2 * (ε * q₀)) * η = 16 * K * (K * ε ^ 3 + q₀ * ε) * ε ^ 3 := by
      rw [hη]; ring
    have h1 : 16 * K * (K * ε ^ 3 + q₀ * ε) * ε ^ 3 ≤ 16 * K * ((K + q₀) * ε) * ε ^ 3 := by
      gcongr
      linarith
    have h3 := mul_lt_mul_of_pos_right hε5 (pow_pos hε 3)
    have h4 : 0 ≤ ε ^ 4 := by positivity
    rw [e1]
    linarith
  exact cluster_lower hν hc (hz ν₁ (hn₁.trans hB) hre₁) (hz ν₂ (hn₂.trans hB) hre₂)
    (by positivity) hsep' hQ hη0 hcond hμ hw

/-- The entries of `z • I` are at most `|z|`. -/
@[tmio T, powerlib_foundation] theorem norm_smul_one_apply_le {κ : Type*} [DecidableEq κ]
    (z : ℂ) (i j : κ) : ‖(z • (1 : Matrix κ κ ℂ)) i j‖ ≤ ‖z‖ := by
  rw [Matrix.smul_apply, one_apply]
  split_ifs <;> simp

end Estimates

/-! ### Second-order Floquet stability and instability -/

namespace Data

variable {α β : Type*} (d : Data ι α β)

/-- The slow flow couples only modes with the same multiplier `e^{Tλ}`. -/
@[tmio T, powerlib_foundation] theorem slow_apply_eq_zero (hω : d.ω ≠ 0) (ε : ℝ) {i j : ι}
    (h : cexp ((2 * Real.pi / d.ω : ℝ) * d.lam i) ≠ cexp ((2 * Real.pi / d.ω : ℝ) * d.lam j)) :
    d.slow ε i j = 0 := by
  simp [slow, Mhat, Nhat, secular_apply_eq_zero _ _ _ hω h]

/-- `‖C(t) − I‖ ≤ ε(‖W‖ + ‖V‖ + ‖W‖‖V‖)` for `0 ≤ ε ≤ 1`. -/
@[tmio T, powerlib_foundation] theorem norm_nearId_sub_one_le {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (t : ℝ) :
    ‖d.nearId ε t - 1‖ ≤ ε * (‖d.W t‖ + ‖d.V t‖ + ‖d.W t‖ * ‖d.V t‖) := by
  have e : d.nearId ε t - 1 = (ε : ℂ) • d.W t + (ε : ℂ) ^ 2 • d.V t +
      (ε : ℂ) ^ 3 • (d.W t * d.V t) := by
    rw [nearId]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc,
      mul_smul_comm]
    module
  have hn : ∀ k : ℕ, ‖(ε : ℂ) ^ k‖ = ε ^ k := fun k => by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hε0]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [norm_smul, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε0, hn, hn]
  have h2 : ε ^ 2 ≤ ε := by nlinarith
  have h3 : ε ^ 3 ≤ ε := by nlinarith [pow_nonneg hε0 2]
  have hWV := norm_mul_le (d.W t) (d.V t)
  nlinarith [norm_nonneg (d.W t), norm_nonneg (d.V t), norm_nonneg (d.W t * d.V t),
    mul_nonneg (norm_nonneg (d.W t)) (norm_nonneg (d.V t))]

/-- `‖B‖ = ‖εM̂ + ε²N̂‖ ≤ ε(‖M̂‖ + ‖N̂‖)` for `0 ≤ ε ≤ 1`. -/
@[tmio T, powerlib_foundation] theorem norm_slow_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ‖d.slow ε‖ ≤ ε * (‖d.Mhat‖ + ‖d.Nhat‖) := by
  rw [slow]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε0]
  have h2 : ε ^ 2 ≤ ε := by nlinarith
  nlinarith [norm_nonneg d.Mhat, mul_le_mul_of_nonneg_right h2 (norm_nonneg d.Nhat)]

variable {Z : Type*} [Fintype Z] [DecidableEq Z] (e : Data (Fin 2 ⊕ Z) α β)

/-- The cluster block of the slow flow is `εS₁ + ε²S₂`, `S₁ = M̂₁₁`, `S₂ = N̂₁₁`. -/
@[tmio T, powerlib_foundation] theorem toBlocks₁₁_slow (ε : ℝ) :
    (e.slow ε).toBlocks₁₁ = (ε : ℂ) • e.Mhat.toBlocks₁₁ + (ε : ℂ) ^ 2 • e.Nhat.toBlocks₁₁ := by
  ext i j
  simp [slow, toBlocks₁₁]

/-- **The approximate monodromy is block diagonal.** With the cluster multipliers
`e^{Tλ_{inl i}} = c` and the others `≠ c`,
`e^{TΛ}(I + TB + (T²/2)B²) = diag(c q(TB₁₁), E_z q(TB₂₂))`, `q(X) = I + X + X²/2`. -/
@[tmio T, powerlib_foundation] theorem monodromy_fromBlocks (hω : e.ω ≠ 0) {c : ℂ}
    (hc : ∀ i, cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inl i)) = c)
    (hnr : ∀ z, cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z)) ≠ c) (ε : ℝ) :
    NormedSpace.exp ((2 * Real.pi / e.ω) • diagonal e.lam) * e.flow2 ε (2 * Real.pi / e.ω) =
      fromBlocks (c • (1 + ((2 * Real.pi / e.ω : ℝ) : ℂ) • (e.slow ε).toBlocks₁₁ +
          (((2 * Real.pi / e.ω : ℝ) : ℂ) ^ 2 / 2) •
            ((e.slow ε).toBlocks₁₁ * (e.slow ε).toBlocks₁₁))) 0 0
        (diagonal (fun z => cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z))) *
          (1 + ((2 * Real.pi / e.ω : ℝ) : ℂ) • (e.slow ε).toBlocks₂₂ +
            (((2 * Real.pi / e.ω : ℝ) : ℂ) ^ 2 / 2) •
              ((e.slow ε).toBlocks₂₂ * (e.slow ε).toBlocks₂₂))) := by
  set T := 2 * Real.pi / e.ω
  have hB : e.slow ε = fromBlocks (e.slow ε).toBlocks₁₁ 0 0 (e.slow ε).toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks (e.slow ε)]
    congr 1
    · ext i z
      exact e.slow_apply_eq_zero hω ε (by rw [hc]; exact (hnr z).symm)
    · ext z i
      exact e.slow_apply_eq_zero hω ε (by rw [hc]; exact hnr z)
  have hE : NormedSpace.exp (T • diagonal e.lam) =
      fromBlocks (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0
        (diagonal fun z => cexp ((T : ℂ) * e.lam (Sum.inr z))) := by
    rw [exp_smul_diagonal, smul_one_eq_diagonal, fromBlocks_diagonal]
    congr 1
    funext x
    rcases x with i | z
    · simp [hc]
    · rfl
  rw [hE, flow2, hB, ← fromBlocks_one, fromBlocks_smul, fromBlocks_multiply, fromBlocks_smul,
    fromBlocks_add, fromBlocks_add, fromBlocks_multiply]
  simp

/-- **Second-order Floquet stability at a cluster (modal form).** Let the two cluster modes have
the multiplier `e^{Tλ} = c`, `|c| = 1`, `T = 2π/ω`, and every other mode `|e^{Tλ_z}| < 1`. If for
all small `ε > 0` both roots of the cluster slow flow `εS₁ + ε²S₂` (`S₁ = M̂₁₁`, `S₂ = N̂₁₁`) have
real part `≤ −κε²` and are `sε` apart, then for all small `ε > 0`, every bounded `ε³`-remainder
`R` and every fundamental matrix `X` of `ẋ = (Λ + εM + ε²N + ε³R) x`, every Floquet multiplier
`μ` of `X(T)` has `|μ| < 1` (`monodromy_second`, `monodromy_fromBlocks`, `cluster_lower`,
`rest_lower`). -/
@[tmio T, powerlib_foundation] theorem modal_stable2 (hω : 0 < e.ω) {c : ℂ} (hc1 : ‖c‖ = 1)
    (hc : ∀ i, cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inl i)) = c)
    (hrest : ∀ z, ‖cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z))‖ < 1) {κ s : ℝ}
    (hκ : 0 < κ) (hs : 0 < s)
    (hroots : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ ν₁ ν₂ : ℂ,
      (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - ((ε : ℂ) • e.Mhat.toBlocks₁₁ +
        (ε : ℂ) ^ 2 • e.Nhat.toBlocks₁₁)).det = (z - ν₁) * (z - ν₂)) →
      ν₁.re ≤ -(κ * ε ^ 2) ∧ ν₂.re ≤ -(κ * ε ^ 2) ∧ s * ε ≤ ‖ν₁ - ν₂‖) (CR : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
      (∀ t ∈ Icc 0 (2 * Real.pi / e.ω), ‖R t‖ ≤ CR) →
      ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
      (∀ t, HasDerivAt X (e.sys ε R t * X t) t) →
      ∀ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 → X (2 * Real.pi / e.ω) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  set T := 2 * Real.pi / e.ω with hT
  have hT0 : 0 < T := by positivity
  have hnr : ∀ z, cexp ((T : ℂ) * e.lam (Sum.inr z)) ≠ c := fun z h => by
    have := hrest z
    rw [h, hc1] at this
    exact lt_irrefl 1 this
  obtain ⟨Km, hKm⟩ := e.monodromy_second hω CR
  obtain ⟨δ, hδ, hδz⟩ : ∃ δ > 0, ∀ z, ‖cexp ((T : ℂ) * e.lam (Sum.inr z))‖ ≤ 1 - δ := by
    rcases isEmpty_or_nonempty Z with hZ | hZ
    · exact ⟨1, one_pos, fun z => (IsEmpty.false z).elim⟩
    · obtain ⟨z₀, -, hz₀⟩ := Finset.exists_max_image Finset.univ
        (fun z => ‖cexp ((T : ℂ) * e.lam (Sum.inr z))‖) Finset.univ_nonempty
      refine ⟨1 - ‖cexp ((T : ℂ) * e.lam (Sum.inr z₀))‖, by linarith [hrest z₀],
        fun z => ?_⟩
      have := hz₀ z (Finset.mem_univ z)
      linarith
  set b := ‖e.Mhat‖ + ‖e.Nhat‖ with hb
  have hb0 : 0 ≤ b := add_nonneg (norm_nonneg _) (norm_nonneg _)
  set w0 := ‖e.W 0‖ + ‖e.V 0‖ + ‖e.W 0‖ * ‖e.V 0‖ with hw0
  have hw00 : 0 ≤ w0 := add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  set q₀ := T * b + T ^ 2 * b ^ 2 / 2 with hq₀
  have hq₀0 : 0 ≤ q₀ := add_nonneg (mul_nonneg hT0.le hb0)
    (div_nonneg (mul_nonneg (sq_nonneg T) (sq_nonneg b)) zero_le_two)
  set K := |Km| with hK
  have hK0 : 0 ≤ K := abs_nonneg _
  clear_value b w0 q₀ K
  filter_upwards [hroots, Ioo_mem_nhdsGT one_pos,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * w0 + 1) by positivity),
    Ioo_mem_nhdsGT (show (0 : ℝ) < δ / (2 * K + q₀ + 1) by positivity),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * T * b + 1) by positivity),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * κ / (T ^ 3 * b ^ 4 + 1) by positivity),
    Ioo_mem_nhdsGT (show (0 : ℝ) < T ^ 2 * κ * s / (128 * K * (K + q₀) + 1) by positivity)]
    with ε hroot ⟨hε0, hε1⟩ ⟨_, hεC⟩ ⟨_, hεδ⟩ ⟨_, hεT⟩ ⟨_, hε4⟩ ⟨_, hε5⟩
  intro R hR X hX0 hX μ v hv hμv
  by_contra hlt
  rw [not_lt] at hlt
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hε3 : ε ^ 3 ≤ ε := by nlinarith [pow_nonneg hε0.le 2]
  -- the transformation is near the identity
  have hC : ‖e.nearId ε 0 - 1‖ ≤ 1 / 2 := by
    refine (e.norm_nearId_sub_one_le hε0.le hε1.le 0).trans ?_
    rw [lt_div_iff₀ (by positivity)] at hεC
    nlinarith
  -- the monodromy bound and the pseudo-eigenvector
  have hm := hKm ε hε0.le hε1.le R hR X hX0 hX
  rw [Matrix.mul_assoc (e.nearId ε 0)] at hm
  have hm' : ‖X T * e.nearId ε 0 - e.nearId ε 0 *
      (NormedSpace.exp (T • diagonal e.lam) * e.flow2 ε T)‖ ≤ K * ε ^ 3 :=
    hm.trans (mul_le_mul_of_nonneg_right ((le_abs_self Km).trans_eq hK.symm) (by positivity))
  obtain ⟨w, hw, -, hwb⟩ := pseudo_eig hC hm' hv hμv
  rw [e.monodromy_fromBlocks hω.ne' hc (fun z => hnr z) ε] at hwb
  set B₁ := (e.slow ε).toBlocks₁₁
  set B₂ := (e.slow ε).toBlocks₂₂
  set Ez := diagonal fun z => cexp ((T : ℂ) * e.lam (Sum.inr z))
  have hsplit : (μ • (1 : Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ) - fromBlocks
      (c • (1 + (T : ℂ) • B₁ + ((T : ℂ) ^ 2 / 2) • (B₁ * B₁))) 0 0
      (Ez * (1 + (T : ℂ) • B₂ + ((T : ℂ) ^ 2 / 2) • (B₂ * B₂)))) *ᵥ w =
      Sum.elim ((μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          c • (1 + (T : ℂ) • B₁ + ((T : ℂ) ^ 2 / 2) • (B₁ * B₁))) *ᵥ (w ∘ Sum.inl))
        ((μ • (1 : Matrix Z Z ℂ) - Ez * (1 + ((T : ℂ) • B₂ + ((T : ℂ) ^ 2 / 2) • (B₂ * B₂))))
          *ᵥ (w ∘ Sum.inr)) := by
    rw [← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
      fromBlocks_mulVec]
    simp only [smul_zero, neg_zero, add_zero, zero_mulVec, zero_add, add_assoc,
      ← sub_eq_add_neg]
  rw [hsplit] at hwb
  set η := 2 * (K * ε ^ 3) with hη
  have hη0 : 0 ≤ η := by positivity
  have hcl := (norm_comp_le _).1.trans hwb
  have hrs := (norm_comp_le _).2.trans hwb
  rw [Sum.elim_comp_inl] at hcl
  rw [Sum.elim_comp_inr] at hrs
  -- block norms
  have hBn : ‖e.slow ε‖ ≤ ε * b := (e.norm_slow_le hε0.le hε1.le).trans_eq (by rw [hb])
  have hB₁ : ‖B₁‖ ≤ ε * b := (BlockAveraging.norm_toBlocks_le _).1.trans hBn
  have hB₂ : ‖B₂‖ ≤ ε * b := (BlockAveraging.norm_toBlocks_le _).2.2.2.trans hBn
  rcases norm_le_blocks w with hwl | hwr
  · -- the cluster block
    have hwl0 : w ∘ Sum.inl ≠ 0 := fun h0 => hw (by
      rw [h0, norm_zero] at hwl; exact norm_le_zero_iff.1 hwl)
    have hr : ∀ ν₁ ν₂ : ℂ, (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - B₁).det =
        (z - ν₁) * (z - ν₂)) → ν₁.re ≤ -(κ * ε ^ 2) ∧ ν₂.re ≤ -(κ * ε ^ 2) ∧
          s * ε ≤ ‖ν₁ - ν₂‖ := fun ν₁ ν₂ h => hroot ν₁ ν₂ (by rwa [← e.toBlocks₁₁_slow ε])
    have := cluster_lower_eps hT0 hε0 hε1 hs hb0 hK0 hB₁ hr hεT hε4
      (by rw [← hq₀]; exact hε5) hc1 hlt hwl0
    linarith [mul_le_mul_of_nonneg_left hwl hη0]
  · -- the non-critical block
    have hQ₂ : ‖(T : ℂ) • B₂ + ((T : ℂ) ^ 2 / 2) • (B₂ * B₂)‖ ≤ ε * q₀ :=
      (norm_quadPart_eps hT0.le hε0.le hε1.le hB₂).trans_eq (by rw [hq₀])
    have hr := rest_lower (e := fun z => cexp ((T : ℂ) * e.lam (Sum.inr z))) hδ.le hδz hQ₂ hlt
      (w ∘ Sum.inr)
    have hwr0 : 0 < ‖w ∘ Sum.inr‖ := lt_of_lt_of_le (norm_pos_iff.2 hw) hwr
    have h1 : (δ - ε * q₀) * ‖w ∘ Sum.inr‖ ≤ η * ‖w ∘ Sum.inr‖ :=
      hr.trans (hrs.trans (mul_le_mul_of_nonneg_left hwr hη0))
    have h2 : η < δ - ε * q₀ := by
      rw [lt_div_iff₀ (by positivity)] at hεδ
      have : K * ε ^ 3 ≤ K * ε := mul_le_mul_of_nonneg_left hε3 hK0
      rw [hη]
      linarith
    have := mul_lt_mul_of_pos_right h2 hwr0
    linarith

/-- **Second-order Floquet instability at a cluster (modal form).** Let the two cluster modes
have the multiplier `e^{Tλ} = c`, `|c| = 1`, `T = 2π/ω`, and every other mode `e^{Tλ_z} ≠ c`.
If for all small `ε > 0` the cluster slow flow `εS₁ + ε²S₂` (`S₁ = M̂₁₁`, `S₂ = N̂₁₁`) has a root
`ν₁` with `Re ν₁ ≥ κε²`, at least `sε` from the other root, then for all small `ε > 0`, every
bounded `ε³`-remainder `R` and every fundamental matrix `X` of `ẋ = (Λ + εM + ε²N + ε³R) x`, the
monodromy `X(T)` has a Floquet multiplier `|μ| > 1` (`monodromy_second`,
`CombinationAveraging.exists_riccati`, `exists_eig_near_sep`, `norm_quad_ge`). -/
@[tmio T, powerlib_foundation] theorem modal_unstable2 (hω : 0 < e.ω) {c : ℂ} (hc1 : ‖c‖ = 1)
    (hc : ∀ i, cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inl i)) = c)
    (hnr : ∀ z, cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z)) ≠ c) {κ s : ℝ}
    (hκ : 0 < κ) (hs : 0 < s)
    (hroots : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∃ ν₁ ν₂ : ℂ,
      (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - ((ε : ℂ) • e.Mhat.toBlocks₁₁ +
        (ε : ℂ) ^ 2 • e.Nhat.toBlocks₁₁)).det = (z - ν₁) * (z - ν₂)) ∧
      κ * ε ^ 2 ≤ ν₁.re ∧ s * ε ≤ ‖ν₁ - ν₂‖) (CR : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
      (∀ t ∈ Icc 0 (2 * Real.pi / e.ω), ‖R t‖ ≤ CR) →
      ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
      (∀ t, HasDerivAt X (e.sys ε R t * X t) t) →
      ∃ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 ∧ X (2 * Real.pi / e.ω) *ᵥ v = μ • v ∧ 1 < ‖μ‖ := by
  set T := 2 * Real.pi / e.ω with hT
  have hT0 : 0 < T := by positivity
  obtain ⟨Km, hKm⟩ := e.monodromy_second hω CR
  obtain ⟨d₀, hd₀, hd₀z⟩ : ∃ d₀ > 0, ∀ z, d₀ ≤ ‖c - cexp ((T : ℂ) * e.lam (Sum.inr z))‖ := by
    rcases isEmpty_or_nonempty Z with hZ | hZ
    · exact ⟨1, one_pos, fun z => (IsEmpty.false z).elim⟩
    · obtain ⟨z₀, -, hz₀⟩ := Finset.exists_min_image Finset.univ
        (fun z => ‖c - cexp ((T : ℂ) * e.lam (Sum.inr z))‖) Finset.univ_nonempty
      exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (hnr z₀).symm),
        fun z => hz₀ z (Finset.mem_univ z)⟩
  set Ez := diagonal fun z => cexp ((T : ℂ) * e.lam (Sum.inr z)) with hEz
  have hres : ∀ u : Z → ℂ, ‖u‖ ≤ d₀⁻¹ * ‖(c • (1 : Matrix Z Z ℂ) - Ez) *ᵥ u‖ := fun u => by
    rw [inv_mul_eq_div, le_div_iff₀ hd₀, mul_comm]
    exact diag_lower hd₀.le hd₀z u
  set b := ‖e.Mhat‖ + ‖e.Nhat‖ with hb
  have hb0 : 0 ≤ b := add_nonneg (norm_nonneg _) (norm_nonneg _)
  set w0 := ‖e.W 0‖ + ‖e.V 0‖ + ‖e.W 0‖ * ‖e.V 0‖ with hw0
  have hw00 : 0 ≤ w0 := add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  set q₀ := T * b + T ^ 2 * b ^ 2 / 2 with hq₀
  have hq₀0 : 0 ≤ q₀ := add_nonneg (mul_nonneg hT0.le hb0)
    (div_nonneg (mul_nonneg (sq_nonneg T) (sq_nonneg b)) zero_le_two)
  set K := |Km| with hK
  have hK0 : 0 ≤ K := abs_nonneg _
  set Kr := d₀⁻¹ with hKr
  have hKr0 : 0 ≤ Kr := inv_nonneg.2 hd₀.le
  set En := ‖Ez‖ with hEn
  have hEn0 : 0 ≤ En := norm_nonneg _
  set g := 2 * K + q₀ * (1 + En) with hg
  have hg0 : 0 ≤ g := add_nonneg (mul_nonneg zero_le_two hK0)
    (mul_nonneg hq₀0 (add_nonneg zero_le_one hEn0))
  clear_value b w0 q₀ K Kr g
  filter_upwards [hroots, Ioo_mem_nhdsGT one_pos,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * w0 + 1) by positivity),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * T * b + 1) by positivity),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (6 * Kr * g + 1) by positivity),
    Ioo_mem_nhdsGT (show (0 : ℝ) < T * s / (32 * K + 1) by positivity),
    Ioo_mem_nhdsGT (show (0 : ℝ) < T ^ 2 * κ * s / (512 * K * (K + q₀) + 1) by positivity)]
    with ε ⟨ν₁, ν₂, hν, hre, hsep⟩ ⟨hε0, hε1⟩ ⟨_, hεC⟩ ⟨_, hεT⟩ ⟨_, hεR⟩ ⟨_, hεs⟩ ⟨_, hεf⟩
  intro R hR X hX0 hX
  have hε2 : ε ^ 2 ≤ ε := pow_le_of_le_one hε0.le hε1.le (by norm_num)
  have hε3 : ε ^ 3 ≤ ε := pow_le_of_le_one hε0.le hε1.le (by norm_num)
  have hTn : ‖(T : ℂ)‖ = T := by rw [Complex.norm_real, Real.norm_of_nonneg hT0.le]
  -- the transformation is near the identity
  have hC : ‖e.nearId ε 0 - 1‖ ≤ 1 / 2 := by
    have h1 := e.norm_nearId_sub_one_le hε0.le hε1.le 0
    rw [← hw0] at h1
    rw [lt_div_iff₀ (by positivity)] at hεC
    linarith
  obtain ⟨-, hCC, hCC', hCn⟩ := near_one hC
  -- the monodromy bound in the transformed coordinates
  have hm := hKm ε hε0.le hε1.le R hR X hX0 hX
  rw [Matrix.mul_assoc (e.nearId ε 0), e.monodromy_fromBlocks hω.ne' hc hnr ε] at hm
  set C₀ := e.nearId ε 0
  set B₁ := (e.slow ε).toBlocks₁₁
  set B₂ := (e.slow ε).toBlocks₂₂
  set D₁ := c • (1 + (T : ℂ) • B₁ + ((T : ℂ) ^ 2 / 2) • (B₁ * B₁)) with hD₁
  set D₂ := Ez * (1 + (T : ℂ) • B₂ + ((T : ℂ) ^ 2 / 2) • (B₂ * B₂)) with hD₂
  set M' := C₀⁻¹ * X T * C₀ with hM'
  have hMD : ‖M' - fromBlocks D₁ 0 0 D₂‖ ≤ 2 * (K * ε ^ 3) := by
    have e1 : M' - fromBlocks D₁ 0 0 D₂ = C₀⁻¹ * (X T * C₀ - C₀ * fromBlocks D₁ 0 0 D₂) := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hCC', Matrix.one_mul]
    rw [e1]
    refine (norm_mul_le _ _).trans (mul_le_mul hCn (hm.trans ?_) (norm_nonneg _) zero_le_two)
    exact mul_le_mul_of_nonneg_right ((le_abs_self Km).trans_eq hK.symm) (by positivity)
  set P := M'.toBlocks₁₁
  set Q := M'.toBlocks₁₂
  set Rb := M'.toBlocks₂₁
  set S := M'.toBlocks₂₂
  obtain ⟨h11, h12, h21, h22⟩ := BlockAveraging.norm_toBlocks_le (M' - fromBlocks D₁ 0 0 D₂)
  have hPD : ‖P - D₁‖ ≤ 2 * (K * ε ^ 3) := h11.trans hMD
  have hQn : ‖Q‖ ≤ 2 * (K * ε ^ 3) := by
    have e1 : (M' - fromBlocks D₁ 0 0 D₂).toBlocks₁₂ = Q - 0 := rfl
    rw [e1, sub_zero] at h12
    exact h12.trans hMD
  have hRn : ‖Rb‖ ≤ 2 * (K * ε ^ 3) := by
    have e1 : (M' - fromBlocks D₁ 0 0 D₂).toBlocks₂₁ = Rb - 0 := rfl
    rw [e1, sub_zero] at h21
    exact h21.trans hMD
  have hSD : ‖S - D₂‖ ≤ 2 * (K * ε ^ 3) := h22.trans hMD
  -- block norms of the slow flow
  have hBn : ‖e.slow ε‖ ≤ ε * b := (e.norm_slow_le hε0.le hε1.le).trans_eq (by rw [hb])
  have hB₁ : ‖B₁‖ ≤ ε * b := (BlockAveraging.norm_toBlocks_le _).1.trans hBn
  have hB₂ : ‖B₂‖ ≤ ε * b := (BlockAveraging.norm_toBlocks_le _).2.2.2.trans hBn
  have hQ₁ : ‖(T : ℂ) • B₁ + ((T : ℂ) ^ 2 / 2) • (B₁ * B₁)‖ ≤ ε * q₀ :=
    (norm_quadPart_eps hT0.le hε0.le hε1.le hB₁).trans_eq (by rw [hq₀])
  have hQ₂ : ‖(T : ℂ) • B₂ + ((T : ℂ) ^ 2 / 2) • (B₂ * B₂)‖ ≤ ε * q₀ :=
    (norm_quadPart_eps hT0.le hε0.le hε1.le hB₂).trans_eq (by rw [hq₀])
  have hKε : 2 * (K * ε ^ 3) ≤ ε * (2 * K) := by
    linarith [mul_le_mul_of_nonneg_left hε3 hK0]
  have hKg : ε * (2 * K) ≤ ε * g := mul_le_mul_of_nonneg_left
    (by rw [hg]; linarith [mul_nonneg hq₀0 (add_nonneg zero_le_one hEn0)]) hε0.le
  -- the Riccati decoupling of the cluster
  have hPc : ‖P - c • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ ε * g := by
    have e1 : P - c • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (P - D₁) + c • ((T : ℂ) • B₁ + ((T : ℂ) ^ 2 / 2) • (B₁ * B₁)) := by
      rw [hD₁, add_assoc, smul_add]; abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hc1, one_mul]
    have : ε * q₀ ≤ ε * (q₀ * (1 + En)) := by
      have := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hEn0 : (1 : ℝ) ≤ 1 + En) hq₀0
      rw [mul_one] at this
      exact mul_le_mul_of_nonneg_left this hε0.le
    rw [hg]
    linarith
  have hSE : ‖S - Ez‖ ≤ ε * g := by
    have e1 : S - Ez = (S - D₂) + Ez * ((T : ℂ) • B₂ + ((T : ℂ) ^ 2 / 2) • (B₂ * B₂)) := by
      rw [hD₂, add_assoc, Matrix.mul_add, Matrix.mul_one]; abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have h1 := (norm_mul_le Ez _).trans (mul_le_mul_of_nonneg_left hQ₂ hEn0)
    have : En * (ε * q₀) ≤ ε * (q₀ * (1 + En)) := by
      linarith [mul_nonneg hε0.le hq₀0]
    rw [hg]
    linarith
  have h6 : 6 * Kr * (ε * g) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hεR
    linarith
  obtain ⟨Y, hYn, hY⟩ := CombinationAveraging.exists_riccati hKr0 hres hPc
    (hQn.trans (hKε.trans hKg)) (hRn.trans (hKε.trans hKg)) hSE h6
  -- the reduced cluster `P + Q Y` is within `4Kε³` of `c q(T B₁)`
  have hPY : ‖P + Q * Y - D₁‖ ≤ 4 * (K * ε ^ 3) := by
    have e1 : P + Q * Y - D₁ = (P - D₁) + Q * Y := by abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖Q * Y‖ ≤ 2 * (K * ε ^ 3) * (2 * Kr * (ε * g)) :=
      (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul hQn hYn (norm_nonneg _) (by positivity))
    have h2 : 2 * (K * ε ^ 3) * (2 * Kr * (ε * g)) ≤ 2 * (K * ε ^ 3) :=
      mul_le_of_le_one_right (by positivity)
        (by linarith [mul_nonneg hKr0 (mul_nonneg hε0.le hg0)])
    linarith
  -- the roots of `c q(T B₁)`
  have hν' : ∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - B₁).det = (z - ν₁) * (z - ν₂) := by
    intro z; have := hν z; rwa [← e.toBlocks₁₁_slow ε] at this
  obtain ⟨hn₁, hn₂⟩ := norm_root_le hν'
  have hTb : T * (ε * b) ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hεT
    linarith
  have hsm : ∀ ν : ℂ, ‖ν‖ ≤ ε * b → ‖(T : ℂ) * ν‖ ≤ 1 / 2 := fun ν hn => by
    rw [norm_mul, hTn]
    exact (mul_le_mul_of_nonneg_left hn hT0.le).trans hTb
  set x₁ := c * (1 + (T : ℂ) * ν₁ + ((T : ℂ) * ν₁) ^ 2 / 2) with hx₁
  set x₂ := c * (1 + (T : ℂ) * ν₂ + ((T : ℂ) * ν₂) ^ 2 / 2) with hx₂
  have h0 : ∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - D₁).det = (z - x₁) * (z - x₂) :=
    fun z => det_quad hν' z c T
  have hu : ‖(T : ℂ) * ν₁ + ((T : ℂ) * ν₁) ^ 2 / 2‖ ≤ ε * q₀ := by
    have hn : ‖(T : ℂ) * ν₁‖ ≤ T * (ε * b) := by
      rw [norm_mul, hTn]; exact mul_le_mul_of_nonneg_left (hn₁.trans hB₁) hT0.le
    have h1 : ‖(T : ℂ) * ν₁ + ((T : ℂ) * ν₁) ^ 2 / 2‖ ≤
        ‖(T : ℂ) * ν₁‖ + ‖(T : ℂ) * ν₁‖ ^ 2 / 2 := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_div, norm_pow, Complex.norm_two]
    have h2 : ‖(T : ℂ) * ν₁‖ ^ 2 ≤ (T * (ε * b)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have h3 : ε ^ 2 * (T ^ 2 * b ^ 2 / 2) ≤ ε * (T ^ 2 * b ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hε2 (by positivity)
    rw [hq₀]
    linarith
  have ha : ∀ i j, ‖(x₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - D₁) i j‖ ≤ 2 * (ε * q₀) := by
    intro i j
    have e1 : x₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - D₁ =
        (c * ((T : ℂ) * ν₁ + ((T : ℂ) * ν₁) ^ 2 / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          c • ((T : ℂ) • B₁ + ((T : ℂ) ^ 2 / 2) • (B₁ * B₁)) := by
      rw [hD₁, hx₁]; module
    rw [e1, Matrix.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    have h1 := norm_smul_one_apply_le (c * ((T : ℂ) * ν₁ + ((T : ℂ) * ν₁) ^ 2 / 2)) i j
    have h2 := LTI.entry_le_opNorm (c • ((T : ℂ) • B₁ + ((T : ℂ) ^ 2 / 2) • (B₁ * B₁))) i j
    rw [norm_mul, hc1, one_mul] at h1
    rw [norm_smul, hc1, one_mul] at h2
    linarith
  have he : ∀ i j, ‖(P + Q * Y - D₁) i j‖ ≤ 4 * (K * ε ^ 3) := fun i j =>
    (LTI.entry_le_opNorm _ i j).trans hPY
  have hs' : 0 < T * s * ε / 2 := by positivity
  have hsep' : T * s * ε / 2 ≤ ‖x₁ - x₂‖ := by
    have e1 : x₁ - x₂ = c * ((1 + (T : ℂ) * ν₁ + ((T : ℂ) * ν₁) ^ 2 / 2) -
        (1 + (T : ℂ) * ν₂ + ((T : ℂ) * ν₂) ^ 2 / 2)) := by rw [hx₁, hx₂]; ring
    rw [e1, norm_mul, hc1, one_mul]
    refine le_trans ?_ (norm_quad_sub_ge (hsm ν₁ (hn₁.trans hB₁)) (hsm ν₂ (hn₂.trans hB₁)))
    rw [← mul_sub, norm_mul, hTn]
    have := mul_le_mul_of_nonneg_left hsep hT0.le
    linarith
  have hse : 4 * (4 * (K * ε ^ 3)) ≤ T * s * ε / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hεs
    have h1 : K * ε ^ 3 ≤ K * ε ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0.le hε1.le (by norm_num)) hK0
    have h2 := mul_le_mul_of_nonneg_right hεs.le hε0.le
    linarith [pow_pos hε0 2]
  obtain ⟨y, hy0, hy⟩ := exists_eig_near_sep h0 ha he hs' hsep' hse
  -- `|x₁| ≥ 1 + Tκε²/2` and the error is smaller
  have hx₁n : 1 + T * (κ * ε ^ 2) / 2 ≤ ‖x₁‖ := by
    rw [hx₁, norm_mul, hc1, one_mul]
    refine norm_quad_ge (by positivity) ?_ (hsm ν₁ (hn₁.trans hB₁))
    rw [re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left hre hT0.le
  have herr : 4 * (4 * (2 * (ε * q₀)) * (4 * (K * ε ^ 3)) + 2 * (4 * (K * ε ^ 3)) ^ 2) /
      (T * s * ε / 2) < T * (κ * ε ^ 2) / 2 := by
    rw [div_lt_iff₀ hs']
    rw [lt_div_iff₀ (by positivity)] at hεf
    have h1 := mul_lt_mul_of_pos_right hεf (pow_pos hε0 3)
    have h2 : K * K * ε ^ 6 ≤ K * K * ε ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε0.le hε1.le (by norm_num))
        (mul_nonneg hK0 hK0)
    have h3 : 0 ≤ ε ^ 4 := by positivity
    linarith
  have hy1 : 1 < ‖y‖ := by
    have := norm_sub_norm_le x₁ y
    linarith
  -- lift the eigenvector of `P + Q Y` to `X(T)`
  obtain ⟨u, hu0, hyu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hy0
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hyu
  have hlift := CombinationAveraging.mulVec_of_riccati hY hyu.symm
  rw [fromBlocks_toBlocks] at hlift
  refine ⟨y, C₀ *ᵥ Sum.elim u (Y *ᵥ u), fun h0' => hu0 ?_, ?_, hy1⟩
  · have h1 : Sum.elim u (Y *ᵥ u) = 0 := by
      rw [← one_mulVec (Sum.elim u (Y *ᵥ u)), ← hCC', ← mulVec_mulVec, h0', mulVec_zero]
    funext i
    exact congrFun h1 (Sum.inl i)
  · have hXC : X T * C₀ = C₀ * M' := by
      rw [hM', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hCC, Matrix.one_mul]
    rw [mulVec_mulVec, hXC, ← mulVec_mulVec, hlift, mulVec_smul]


/-- **Floquet stability at a tongue tip.** With the cluster as in `modal_stable2` and a stable
rest, let the first-order cluster slow flow `S₁ = M̂₁₁` be singular with `Re tr S₁ < 0` (the tip
of the first-order tongue) and let `κ₂ = tipCoeff S₁ S₂` (`S₂ = N̂₁₁`) have `Re κ₂ < 0`: for all
small `ε > 0` every Floquet multiplier has `|μ| < 1` (`tip_roots_neg`, `modal_stable2`). -/
@[tmio T, powerlib_foundation] theorem tip_stable2 (hω : 0 < e.ω) {c : ℂ} (hc1 : ‖c‖ = 1)
    (hc : ∀ i, cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inl i)) = c)
    (hrest : ∀ z, ‖cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z))‖ < 1)
    (hdet : e.Mhat.toBlocks₁₁.det = 0) (htr : e.Mhat.toBlocks₁₁.trace.re < 0)
    (hκ : (tipCoeff e.Mhat.toBlocks₁₁ e.Nhat.toBlocks₁₁).re < 0) (CR : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
      (∀ t ∈ Icc 0 (2 * Real.pi / e.ω), ‖R t‖ ≤ CR) →
      ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
      (∀ t, HasDerivAt X (e.sys ε R t * X t) t) →
      ∀ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 → X (2 * Real.pi / e.ω) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  have hτ : e.Mhat.toBlocks₁₁.trace ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at htr; exact lt_irrefl 0 htr
  exact e.modal_stable2 hω hc1 hc hrest (by linarith) (half_pos (norm_pos_iff.2 hτ))
    (tip_roots_neg hdet htr hκ) CR

/-- **Floquet instability at a tongue tip.** With the cluster as in `modal_unstable2`, a singular
`S₁ = M̂₁₁` with `tr S₁ ≠ 0` and `Re κ₂ > 0` (`κ₂ = tipCoeff S₁ S₂`, `S₂ = N̂₁₁`): for all small
`ε > 0` the monodromy has a multiplier `|μ| > 1` (`tip_roots_pos`, `modal_unstable2`). -/
@[tmio T, powerlib_foundation] theorem tip_unstable2 (hω : 0 < e.ω) {c : ℂ} (hc1 : ‖c‖ = 1)
    (hc : ∀ i, cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inl i)) = c)
    (hnr : ∀ z, cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z)) ≠ c)
    (hdet : e.Mhat.toBlocks₁₁.det = 0) (htr : e.Mhat.toBlocks₁₁.trace ≠ 0)
    (hκ : 0 < (tipCoeff e.Mhat.toBlocks₁₁ e.Nhat.toBlocks₁₁).re) (CR : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
      (∀ t ∈ Icc 0 (2 * Real.pi / e.ω), ‖R t‖ ≤ CR) →
      ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
      (∀ t, HasDerivAt X (e.sys ε R t * X t) t) →
      ∃ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 ∧ X (2 * Real.pi / e.ω) *ᵥ v = μ • v ∧ 1 < ‖μ‖ :=
  e.modal_unstable2 hω hc1 hc hnr (half_pos hκ) (half_pos (norm_pos_iff.2 htr))
    (tip_roots_pos hdet htr hκ) CR

/-- **The corrected threshold at Floquet level** (five-types conclusion 4), in `TongueQuadratic`'s
variables. At a first-order tip (`det S₁ = 0`, `Re tr S₁ < 0`, stable rest), let the critical
damping be `σ = εG/2 + ε²σ₂` (`G > 0` the first-order pump `|𝒢|`; `εσ₂` is carried by `S₂`) and
let `Re κ₂ = c − σ₂`, `κ₂ = tipCoeff S₁ S₂`: `c` is the true second-order growth coefficient.
With `ε₁ = 2σ/G`, `χ = ε₁² c/σ`, `x = ε/ε₁`: for all small `ε > 0`, `x + χx² < 1` gives Floquet
stability and `x + χx² > 1` a Floquet multiplier `|μ| > 1` (`σ(x + χx² − 1) = ε²(c − σ₂)`,
`growth_eq`; `tip_stable2`, `tip_unstable2`). -/
@[tmio T, powerlib_foundation] theorem tip_threshold (hω : 0 < e.ω) {c : ℂ} (hc1 : ‖c‖ = 1)
    (hc : ∀ i, cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inl i)) = c)
    (hrest : ∀ z, ‖cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z))‖ < 1)
    (hdet : e.Mhat.toBlocks₁₁.det = 0) (htr : e.Mhat.toBlocks₁₁.trace.re < 0) {G c₂ σ₂ : ℝ}
    (hG : 0 < G) (hκ : (tipCoeff e.Mhat.toBlocks₁₁ e.Nhat.toBlocks₁₁).re = c₂ - σ₂) (CR : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ σ : ℝ, σ = ε * G / 2 + ε ^ 2 * σ₂ →
      (ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ / σ * (ε / (2 * σ / G)) ^ 2 < 1 →
        ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
        (∀ t ∈ Icc 0 (2 * Real.pi / e.ω), ‖R t‖ ≤ CR) →
        ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
        (∀ t, HasDerivAt X (e.sys ε R t * X t) t) →
        ∀ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 → X (2 * Real.pi / e.ω) *ᵥ v = μ • v → ‖μ‖ < 1) ∧
      (1 < ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ / σ * (ε / (2 * σ / G)) ^ 2 →
        ∀ R : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ,
        (∀ t ∈ Icc 0 (2 * Real.pi / e.ω), ‖R t‖ ≤ CR) →
        ∀ X : ℝ → Matrix (Fin 2 ⊕ Z) (Fin 2 ⊕ Z) ℂ, X 0 = 1 →
        (∀ t, HasDerivAt X (e.sys ε R t * X t) t) →
        ∃ (μ : ℂ) (v : Fin 2 ⊕ Z → ℂ), v ≠ 0 ∧ X (2 * Real.pi / e.ω) *ᵥ v = μ • v ∧
          1 < ‖μ‖) := by
  have hτ : e.Mhat.toBlocks₁₁.trace ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at htr; exact lt_irrefl 0 htr
  have hnr : ∀ z, cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z)) ≠ c := fun z h => by
    have := hrest z
    rw [h, hc1] at this
    exact lt_irrefl 1 this
  -- `σ(x + χx² − 1) = ε²(c − σ₂)` with `σ > 0` for small `ε`
  have hkey : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ σ : ℝ, σ = ε * G / 2 + ε ^ 2 * σ₂ → 0 < σ ∧
      σ * (ε / (2 * σ / G) + (2 * σ / G) ^ 2 * c₂ / σ * (ε / (2 * σ / G)) ^ 2 - 1) =
        ε ^ 2 * (c₂ - σ₂) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < G / (2 * |σ₂| + 1) by positivity)]
      with ε ⟨hε0, hεG⟩ σ hσ
    rw [lt_div_iff₀ (by positivity)] at hεG
    have hσ0 : 0 < σ := by
      have h1 : -(ε * |σ₂|) ≤ ε * σ₂ := by
        have := neg_abs_le σ₂
        nlinarith
      have h2 : 0 < G / 2 + ε * σ₂ := by linarith
      rw [hσ, show ε * G / 2 + ε ^ 2 * σ₂ = ε * (G / 2 + ε * σ₂) by ring]
      exact mul_pos hε0 h2
    refine ⟨hσ0, ?_⟩
    rw [← growth_eq hσ0.ne' hG.ne' ε c₂, hσ]
    ring
  rcases lt_trichotomy c₂ σ₂ with h | h | h
  · filter_upwards [hkey, e.tip_stable2 hω hc1 hc hrest hdet htr (by rw [hκ]; linarith) CR]
      with ε hk hS σ hσ
    refine ⟨fun _ => hS, fun hx => absurd ?_ (not_lt.2 (le_of_lt h))⟩
    obtain ⟨hσ0, he⟩ := hk σ hσ
    have h1 := mul_pos hσ0 (sub_pos.2 hx)
    rw [he] at h1
    exact lt_of_mul_lt_mul_left (by linarith) (sq_nonneg ε)
  · filter_upwards [hkey, Ioo_mem_nhdsGT one_pos] with ε hk ⟨hε0, _⟩ σ hσ
    obtain ⟨hσ0, he⟩ := hk σ hσ
    rw [show c₂ - σ₂ = 0 by linarith, mul_zero] at he
    have h0 := (mul_eq_zero.1 he).resolve_left hσ0.ne'
    exact ⟨fun hx => absurd h0 (by linarith), fun hx => absurd h0 (by linarith)⟩
  · filter_upwards [hkey, Ioo_mem_nhdsGT one_pos,
      e.tip_unstable2 hω hc1 hc hnr hdet hτ (by rw [hκ]; linarith) CR]
      with ε hk ⟨hε0, _⟩ hU σ hσ
    refine ⟨fun hx => absurd ?_ (not_lt.2 (le_of_lt h)), fun _ => hU⟩
    obtain ⟨hσ0, he⟩ := hk σ hσ
    have h1 := mul_neg_of_pos_of_neg hσ0 (sub_neg.2 hx)
    rw [he] at h1
    have h2 : 0 < ε ^ 2 := by positivity
    by_contra h3
    exact absurd h1 (not_lt.2 (mul_nonneg h2.le (by linarith)))

end Data

end powerlib.ParametricResonance.SecondOrderAveraging
