import theorem.ParametricResonance.KreinSelection
import theorem.PowerSystem.Network.WeightedLaplacian
import Mathlib.LinearAlgebra.SymplecticGroup

/-! # Networked oscillators (Chikmagalur–Bamieh) in the general form

The network model `φ̈ + D φ̇ + (L + ε P cos ω t) φ = 0` as a value of the general form
`ẏ = [A₀ + ε Re{A₁ e^{jω_p t}}] y`: the Hamiltonian / port-Hamiltonian embedding, the modes, left
eigenvectors and coupling coefficients in closed form, the paper's Theorem 1 within the slow flow,
the two false positives (difference resonance, equal endpoints), full-network modulation, damping
that does not commute with `L`, and two counterexamples to the selection rule without symmetry.

Model boundary.
* Any finite node type `n`; real `L`, `D` and modulation `P` (complex symmetric `P` wherever a
  statement allows it, the generalization of (H2)); state `y = (φ, φ̇)` on `n ⊕ n`;
  `J = [[0, I], [−I, 0]]`, which is `−Matrix.J n` (Mathlib's symplectic `Matrix.J` is
  `[[0, −I], [I, 0]]`); `A₀ = (J − R) H = PH.linearStateMatrix J R H` with `H = diag(L, I)`,
  `R = diag(0, D)` (`stateMatrix`); `A₁ = J P̂`, `P̂ = diag(P, 0)` (`modMatrix`).
* Modes are given by hypotheses `L v = Ω² v`, `‖v‖ = 1` (`modeVec Ω v = [v; jΩ v]`); the paper's
  orthogonal diagonalization `L = V Ω² Vᵀ`, the drift mode `𝟏` and the restriction to `𝟏^⊥` are
  not constructed: statements assume `L ≻ 0` or the eigen-relations directly.
* Instability statements are the first-order slow-flow statements of
  `theorem/ParametricResonance/CombinationTongue.lean` with `K±` of these modes. The averaging
  from the periodic system and the Floquet-level ("`ε → 0`") statements are
  `CombinationAveraging` and, for this embedding, `CombinationDetuned.paper_thm1_unstable` and
  `CombinationDetuned.paper_unstable_mode`. The Floquet-level converse of `cor:thm1` (`|a| > a_lm`
  ⇒ strongly stable, undamped) and the strong stability of the undamped `n`-node network away
  from sum resonances are `KreinGroups.paper_thm1_stable` and `KreinGroups.paper_strong_stable`.
  The damped network and degenerate clusters (`prop:cluster`, `ModeCluster`) at Floquet level
  are in `KreinGroupsDamped` (`paper_damped_stable`, `paper_damped_unstable`,
  `paper_cluster_*`). General periodic `f` (`A₁^{(k)} = 2 f_k J P̂`, by linearity) is in
  `NetworkConclusions`.
* Higher-order tongues of width `O(εⁿ)` (§I-B): `n = 2` for one mode is in `SecondTongue`. The
  three steps G6 recorded here are done there for the Mathieu equation
  `φ̈ + (Ω² + εp cos ω_p t)φ = 0`, `ω_p = Ω + ε²a` (the network with one node): the order-`ε²`
  time scaling with an `O(ε³)` remainder (`SecondTongue.monodromy_detuned2`,
  `SecondTongue.detunedRem2_bound`); the explicit `S₂` on the pair `jΩ`, `−jΩ`
  (`SecondTongue.mathieuData_Mhat`: `S₁ = 0`; `SecondTongue.mathieuData_Nhat`:
  `S₂ = [[−jb, −jc], [jc, jb]]`, `b = a + p²/(12Ω³)`, `c = a₂ = p²/(8Ω³)`); and the pair lemma
  for roots `sε²` apart (`SecondTongue.pair_family`). At Floquet level:
  `SecondTongue.mathieu_second_unstable` (`|a + p²/(12Ω³)| < a₂`) and
  `SecondTongue.mathieu_second_stable` (`> a₂`, undamped), width `2a₂ε²`, centre shifted by
  `−ε²p²/(12Ω³)` (`SecondTongue.mathieu_second_shift`), uniformly over compact sets of `a` and
  with damping `ε²σ̂` (`SecondTongue.mathieu_tongue_unstable`, `mathieu_tongue_damped`,
  `mathieu_tongue_elliptic`). The second tongue of a mode `m` inside the `n`-node network
  (`φ̈ + ε²D̂φ̇ + (L + εP cos ω_p t)φ = 0`, `ω_p = Ω_m + ε²a`, the other modes non-resonant) is
  `NetworkSecondTongue`: `|a + s(m)| < √(a₂(m)² − (d_mm/2)²)` with the centre shift
  `s(m) = Σ_l p_ml²(2Ω_m² − Ω_l²)/(4Ω_mΩ_l²(4Ω_m² − Ω_l²))` and the half-width
  `a₂(m) = Σ_l p_ml²/(8Ω_mΩ_l²)` (`network_tongue_unstable`, `network_tongue_damped`,
  `network_tongue_stable`). Not formalized: the tongues of order `n ≥ 3`.
* Closed-form numbers of the source (Appendix B, table `tab:checks`, Figure `fig:tri`; triangle
  network `w = (1.0, 1.6, 0.7)`): `Ω = 1.583, 2.023`, `K⁺ = (0.14101, 0.07526, 0.04017)`,
  `K⁻ = −0.0753` and the slopes `√K⁺` are proved in `NetworkNumerics` (`triangle_freq`,
  `triangle_sumK`, `triangle_slope`; with a correction of the slope row there). Numerical
  evidence only: the Floquet half-widths, the difference-resonance Floquet growth `5·10⁻¹⁷`;
  node damping with phase-shifted modulation: tips
  `0.0676`, `0.0177`, `0.0012`, `Δ* = −0.0002`, `η = 0.9999`, `0.0021`, `arg K⁺ = −1.39°`,
  `arg K⁻ = −179.76°` (§5 Remark item 3); random 6-dimensional Hamiltonian systems with
  non-symmetric `P̂`: `arg K⁺ = −132.4°, −6.9°, −41.5°`. Proved instead: the closed forms and
  their signs (`sumK_modeVec`, `diffK_eq_neg_sumK`, `Krein.arg_sumK_diffK`), the tongue slope
  (`sum_tongue`), the absence of a difference tongue (`diff_no_tongue`), and non-real `K` without
  symmetry (`counterexample`). The ring `N = 8` cluster norms are proved in `NetworkNumerics`
  (`ringSlope_eight_bounds`); the Kronecker check stays numerical.

Source: "网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05) §1.2 ((G3)
`eq:paper`, (G4) `eq:JH`, (G5) `eq:embed`, (G6) `eq:pH`) and table `tab:dict`, §1.3 (H1)–(H4),
§2 Lemma `lem:paper` ((G9)), §4 Corollaries `cor:thm1`, `cor:diff`, `cor:full`, `cor:damp`, §5 the
corollary of `prop:krein` and Remark item 2, §7 `prop:pbh` with (G13) and the paragraph
"元素分解与'端点相等'", Appendix B. It restates Chikmagalur & Bamieh, arXiv:2406.11117v1: model
(4)–(5) and the generator eigenvectors (7); Theorem 1, eqs. (14), (30), §III-D (33) and
Appendix A (79)–(82); Appendix A (73)–(75) (difference resonance); §II (9)–(11) (full-network
modulation); §I-B and Fig. 1 (damping, first-order tongues only); §IV-A (ring with `P = L`,
widest slope `±1`); §III-C and the conclusions (equal endpoints give zero width). The
counterexamples also serve "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form,
2026-12-05) §2 conclusions 5 and 6 (the Krein rule is not universal; modulated damping breaks it).

Results.
* Embedding (G4)–(G6): definitions `stateMatrix`, `modMatrix`, `modeVec`; `negJ_eq`
  (`J = −Matrix.J = [[0, I], [−I, 0]]`); `negJ_map_conj` (the form `J` is real, `J̄ = J`);
  `stateMatrix_eq` (`A₀ = [[0, I], [−L, −D]]`); `stateMatrix_hamiltonian` ((H1) as
  `A₀ᵀ J + J A₀ = 0` through `Krein.hamiltonian_iff`, and (H2)); `dampingR_posSemidef`
  (`R ⪰ 0`, port-Hamiltonian form);
  `stateMatrix_eig_iff` (modes of the damped `A₀` for any `D`: `y = μ x`,
  `(μ² + μ D + L) x = 0`); `generalForm_eq` (`A₀ + (ε/2)(e A₁ + ē Ā₁)` is the state matrix of
  `L + ε Re(e) P`: the same `ε` on both sides).
* Lemma `lem:paper` and `tab:dict`: `stateMatrix_mulVec_modeVec` (`A₀ r = jΩ r`);
  `kreinQ_modeVec` (`s = 2Ω`, hence (H4): equal Krein signs for `Ω > 0`);
  `kreinLeft_modeVec_dotProduct` (`l_mᴴ [x; y] = (2jΩ_m)⁻¹ (jΩ_m v_mᴴx + v_mᴴy)`);
  `kreinLeft_modeVec` (`l_mᴴ = r_mᴴ J/(2jΩ_m)` is a left eigenvector,
  `l_mᴴ r_n = (Ω_m + Ω_n)/(2Ω_m) v_mᴴ v_n`, `l_mᴴ r̄_n = (Ω_m − Ω_n)/(2Ω_m) v_mᴴ v̄_n`);
  `pump_modeVec` (`g_lm = (j/(2Ω_l)) v_lᴴ P v̄_m`, `h_lm = (j/(2Ω_l)) v_lᴴ P v_m`);
  `sumK_modeVec` (`K⁺_lm = |v_lᵀ P̄ v_m|²/(4Ω_lΩ_m)`, `K⁻_lm = −|v_lᴴ P v_m|²/(4Ω_lΩ_m)`);
  `diffK_eq_neg_sumK` (`K⁻ = −K⁺` for real `P`, `v_l`);
  `damping_eq` (`−diag(0, D) = J [[0, D], [0, 0]]`), `pumpBar_damping` (a modulated damping
  `D`: `l_vᴴ (−diag(0, D)) [x; y] = (j/(2Ω)) vᴴ D y`).
* `cor:thm1`: `sum_tongue` — along `Δ = a ε` the sum-type slow flow is unstable iff
  `|a| < a_lm = |v_lᵀ P̄ v_m|/(2√(Ω_lΩ_m))`. `cor:diff`: `diff_no_tongue`. `cor:full`:
  `full_pump` (`g_lm = (jΩ_m²/(2Ω_l)) v_lᴴ v̄_m`, `h_lm = (jΩ_m²/(2Ω_l)) v_lᴴ v_m`),
  `full_cross_eq_zero` (`Ω_l² ≠ Ω_m²` ⇒ `g_lm = h_lm = 0`, `K± = 0`: `Ã₁` block diagonal on the
  mode pairs), `full_principal` (real unit `v`: `g_mm = jΩ/2`, tongue `|Δ| < |ε| Ω/2`, i.e.
  `ω_p = 2Ω ± εΩ/2`; slope `1` at `Ω = 2` as in §IV-A). `cor:damp`: `damped_re_nonpos`.
* §7: `edge_bilinear` (`xᵀ P y = Σ_e w_e (x_i − x_k)(y_i − y_k)` for `P = B diag(w) Bᵀ`,
  `B = Network.signedIncidence`), `edge_sumK_diffK_eq_zero` (equal endpoint values of `v_l` or
  `v_m` on every modulated edge give `K⁺ = K⁻ = 0`). PBH reading: `Krein.norm_pump_kreinLeft`
  with `kreinQ_modeVec`, `|g_lm| 2Ω_l = |g_ml| 2Ω_m` (not restated).
* Counterexamples: `counterexample` (Hamiltonian `A₀`, non-symmetric complex `P`:
  `K⁺_12 = −j/8`, `K⁻_12 = j/8`, not real); `damping_counterexample` (modulated damping,
  `A₁ = diag(0, −D₁) = J [[0, D₁], [0, 0]]`: `K⁺_12 = K⁻_12 = 1/4`, a difference tongue
  `|Δ| < |ε|/2` with equal Krein signs).
* Appendix B exact checks: "通用式 `K⁺ = g ḡ` 与闭式一致; `K⁻` 为其相反数" are `sumK_modeVec` and
  `diffK_eq_neg_sumK`; "差频假阳性" is `diff_no_tongue`; "相位差两边调制 `arg K⁺ = 0°`,
  `arg K⁻ = 180°`" is `Krein.arg_sumK_diffK` with `kreinQ_modeVec`; "`P̂` 非对称" is
  `counterexample`.

Corrections.
* None in the paper-level claims; precision added: (i) the closed forms of `lem:paper` are for
  real `P` (the paper's case). For a complex symmetric `P` (the (H2) generalization used for the
  phase-shifted modulation of Appendix B) they read `K⁺ = |v_lᵀ P̄ v_m|²/(4Ω_lΩ_m)` and
  `K⁻ = −|v_lᴴ P v_m|²/(4Ω_lΩ_m)` (`sumK_modeVec`); they equal the source's `|v_mᵀ P v_l|²`,
  `|v_mᴴ P v_l|²` for real `P`. (ii) `cor:full`: "`l ≠ m` ⇒ `K± = 0`" needs `Ω_l ≠ Ω_m`
  (`full_cross_eq_zero`) or, for a repeated eigenvalue, orthonormal real `v_l`, `v_m` (the paper's
  orthogonal `V`, via `full_pump`); "`g_mm = jΩ_m/2`" needs a real eigenvector, in general
  `g_mm = (jΩ_m/2) v_mᴴ v̄_m`. (iii) `cor:thm1` is proved for the first-order slow flow with
  `ε ≠ 0`; `Ω_l, Ω_m > 0` is not needed for this equivalence. At Floquet level (undamped):
  `|a| < a_lm` ⇒ unstable is `CombinationDetuned.paper_thm1_unstable`; `|a| > a_lm` ⇒ strongly
  stable, with a non-resonance on the sums `Ω_k + Ω_k'`, is `KreinGroups.paper_thm1_stable`;
  `|a| = a_lm` (nilpotent slow flow, `AveragingUndecided.paper_boundary_nilpotent`) is not
  decided by first-order data (`AveragingUndecided.undecided`). (iv) `cor:damp`: what is new in the
  general form is proved as `σ_m ≥ 0` for every mode of `A₀ = (J − R) H` with `L ≻ 0`, `D ⪰ 0`
  and no commutation (`damped_re_nonpos`, `PH.phSpectral_re_nonpos`) together with
  `stateMatrix_eig_iff`; the thresholds `2σ_m/|g_mm|`, `2√(σ_lσ_m)/(√|K| η)` are
  `CombinationTongue` (d) unchanged. (v) `tab:dict` "`l_mᴴ r_n = δ_mn`" holds for orthonormal
  `v`; `kreinLeft_modeVec` gives the general value. (vi) Remark item 2 ("破坏选择定则的只有非保守
  部分") is illustrated, not proved in general, by the two counterexamples.

Family and connection conclusions.
* No engineering model family and no connection: the network oscillator is a generic
  second-order linear system on any finite graph, every result holds for all `L`, `D`, `P` meeting
  its hypotheses (foundation). The converter models of the five-types document are in
  `theorem/GridTiedConverter`; this module supplies only the structural counterexamples.
-/

noncomputable section
namespace powerlib.ParametricResonance.NetworkOscillator

open Matrix Complex ComplexConjugate
open Combination (sumK diffK charFun)
open Element (pump pumpBar)
open Krein (kreinQ kreinLeft)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## The embedding (G4)–(G6) -/

/-- (G4)–(G6): `A₀ = (J − R) H` (`PH.linearStateMatrix`) with `J = [[0, I], [−I, 0]] = −Matrix.J`,
`R = diag(0, D)`, `H = diag(L, I)`, state `y = (φ, φ̇)`; `D = 0` is the undamped `A₀ = J H`. -/
def stateMatrix (L D : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  PH.linearStateMatrix (-J n ℝ) (fromBlocks 0 0 0 D) (fromBlocks L 0 0 1)

/-- (G4), (G5): the modulation `A₁ = J P̂`, `P̂ = diag(P, 0)`. -/
def modMatrix (P : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  -J n ℂ * fromBlocks P 0 0 0

/-- Lemma `lem:paper`: the mode vector `r = [v; jΩ v]`. -/
def modeVec (Ω : ℝ) (v : n → ℂ) : n ⊕ n → ℂ :=
  Sum.elim v (((Ω : ℂ) * I) • v)

omit [Fintype n] in
/-- The network form in blocks: `J = −Matrix.J = [[0, I], [−I, 0]]` over any commutative ring. -/
@[tmio T, powerlib_foundation] theorem negJ_eq (R : Type*) [CommRing R] :
    -J n R = fromBlocks 0 1 (-1) 0 := by
  simp [J, fromBlocks_neg]

@[tmio T, powerlib_foundation] private theorem negJ_mul_self (R : Type*) [CommRing R] :
    -J n R * -J n R = -1 := by
  rw [neg_mul_neg, J_squared]

omit [Fintype n] in
@[tmio T, powerlib_foundation] private theorem negJ_transpose (R : Type*) [CommRing R] :
    (-J n R)ᵀ = -(-J n R) := by
  rw [transpose_neg, J_transpose]

omit [Fintype n] in
/-- The network form `J` is real: `J̄ = J`. -/
@[tmio T, powerlib_foundation] theorem negJ_map_conj : (-J n ℂ).map conj = -J n ℂ := by
  ext i j
  cases i <;> cases j <;> simp [J, fromBlocks, one_apply, apply_ite]

omit [Fintype n] in
@[tmio T, powerlib_foundation] private theorem negJ_conjTranspose : (-J n ℂ)ᴴ = -(-J n ℂ) := by
  rw [conjTranspose, transpose_neg, J_transpose, neg_neg]
  ext i j
  rw [map_apply]
  cases i <;> cases j <;> simp [J, fromBlocks, one_apply, apply_ite]

/-- `rᴴ J = [jΩ vᴴ, vᴴ]` for `r = [v; jΩ v]`, read against any `[x; y]`. -/
@[tmio T, powerlib_foundation] private theorem star_modeVec_dotProduct_negJ (Ω : ℝ)
    (v x y : n → ℂ) :
    star (modeVec Ω v) ⬝ᵥ (-J n ℂ *ᵥ Sum.elim x y) =
      (Ω : ℂ) * I * (star v ⬝ᵥ x) + star v ⬝ᵥ y := by
  rw [negJ_eq, fromBlocks_mulVec, modeVec, Function.star_sumElim, Sum.elim_comp_inl,
    Sum.elim_comp_inr, sumElim_dotProduct_sumElim]
  simp only [Matrix.zero_mulVec, Matrix.one_mulVec, zero_add, add_zero, Matrix.neg_mulVec,
    star_smul, smul_dotProduct, dotProduct_neg, smul_eq_mul, Complex.star_def, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring

omit [DecidableEq n] in
@[tmio T, powerlib_foundation] private theorem star_modeVec_dotProduct_fromBlocks (Ω : ℝ)
    (P : Matrix n n ℂ) (v x y : n → ℂ) :
    star (modeVec Ω v) ⬝ᵥ (fromBlocks P 0 0 0 *ᵥ Sum.elim x y) = star v ⬝ᵥ (P *ᵥ x) := by
  rw [fromBlocks_mulVec, modeVec, Function.star_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim]
  simp

omit [DecidableEq n] in
@[tmio T, powerlib_foundation] private theorem modeVec_dotProduct_fromBlocks (Ω : ℝ)
    (Q : Matrix n n ℂ) (v x y : n → ℂ) :
    modeVec Ω v ⬝ᵥ (fromBlocks Q 0 0 0 *ᵥ Sum.elim x y) = v ⬝ᵥ (Q *ᵥ x) := by
  rw [fromBlocks_mulVec, modeVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim]
  simp

omit [Fintype n] [DecidableEq n] in
@[tmio T, powerlib_foundation] private theorem smul_sum_elim (μ : ℂ) (x y : n → ℂ) :
    μ • Sum.elim x y = Sum.elim (μ • x) (μ • y) := by
  funext i
  cases i <;> rfl

/-- (G5)/(G6) in block form: `A₀ = (J − R) H = [[0, I], [−L, −D]]`, the first-order form of
`φ̈ + D φ̇ + L φ = 0` in `y = (φ, φ̇)`; `D = 0` gives `A₀ = J H = [[0, I], [−L, 0]]`. -/
@[tmio T, powerlib_foundation] theorem stateMatrix_eq (L D : Matrix n n ℝ) :
    stateMatrix L D = fromBlocks 0 1 (-L) (-D) := by
  simp [stateMatrix, PH.linearStateMatrix, negJ_eq, fromBlocks_multiply, sub_eq_add_neg,
    fromBlocks_neg, fromBlocks_add]

omit [Fintype n] [DecidableEq n] in
@[tmio T, powerlib_foundation] private theorem fromBlocks_transpose_self {P : Matrix n n ℂ}
    (hP : Pᵀ = P) : (fromBlocks P 0 0 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ)ᵀ = fromBlocks P 0 0 0 := by
  rw [fromBlocks_transpose, hP]
  simp

/-- (H1), (H2) hold for the embedding (G5): `A₀ᵀ J + J A₀ = 0` for symmetric `L`
(`Krein.hamiltonian_iff` with `H = diag(L, I)`), and `P̂ = diag(P, 0)` is symmetric for
symmetric `P`. -/
@[tmio T, powerlib_foundation] theorem stateMatrix_hamiltonian {L : Matrix n n ℝ} (hL : Lᵀ = L)
    {P : Matrix n n ℂ} (hP : Pᵀ = P) :
    (stateMatrix L 0)ᵀ * -J n ℝ + -J n ℝ * stateMatrix L 0 = 0 ∧
      (fromBlocks P 0 0 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ)ᵀ = fromBlocks P 0 0 0 := by
  refine ⟨(Krein.hamiltonian_iff (negJ_transpose ℝ) (negJ_mul_self ℝ) _).mp
    ⟨fromBlocks L 0 0 1, by rw [fromBlocks_transpose, hL]; simp, ?_⟩, fromBlocks_transpose_self hP⟩
  rw [stateMatrix, PH.linearStateMatrix, fromBlocks_zero, sub_zero]

omit [DecidableEq n] in
/-- (G6): `R = diag(0, D) ⪰ 0` for `D ⪰ 0` (port-Hamiltonian form). -/
@[tmio T, powerlib_foundation] theorem dampingR_posSemidef {D : Matrix n n ℝ}
    (hD : D.PosSemidef) : (fromBlocks 0 0 0 D : Matrix (n ⊕ n) (n ⊕ n) ℝ).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [IsHermitian, fromBlocks_conjTranspose, hD.1]
    simp
  · rw [← Sum.elim_comp_inl_inr x, fromBlocks_mulVec, Function.star_sumElim, Sum.elim_comp_inl,
      Sum.elim_comp_inr]
    simpa [dotProduct, Fintype.sum_sum_type] using hD.dotProduct_mulVec_nonneg (x ∘ Sum.inr)

@[tmio T, powerlib_foundation] private theorem complexify_stateMatrix (L D : Matrix n n ℝ) :
    Linear.complexify (stateMatrix L D) =
      fromBlocks 0 1 (-Linear.complexify L) (-Linear.complexify D) := by
  rw [stateMatrix_eq, Linear.complexify, fromBlocks_map, Matrix.map_neg _ (map_neg _),
    Matrix.map_neg _ (map_neg _)]
  simp [Linear.complexify]

/-- Modes of the damped embedding for any damping `D`, commuting with `L` or not: `[x; y]` is an
eigenvector of `A₀ = (J − R) H` for `μ` iff `y = μ x` and `(μ² I + μ D + L) x = 0`. -/
@[tmio T, powerlib_foundation] theorem stateMatrix_eig_iff (L D : Matrix n n ℝ) (μ : ℂ)
    (x y : n → ℂ) :
    Linear.complexify (stateMatrix L D) *ᵥ Sum.elim x y = μ • Sum.elim x y ↔
      y = μ • x ∧ μ ^ 2 • x + μ • (Linear.complexify D *ᵥ x) + Linear.complexify L *ᵥ x = 0 := by
  rw [complexify_stateMatrix, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    smul_sum_elim, Sum.elim_eq_iff]
  simp only [zero_mulVec, one_mulVec, zero_add, neg_mulVec]
  constructor
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    rw [mulVec_smul, smul_smul, ← sq] at h
    rw [← h]
    abel
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    rw [mulVec_smul, smul_smul, ← sq]
    rw [← sub_eq_zero, ← neg_eq_zero, ← h]
    abel

/-- Lemma `lem:paper`, right eigenvector: `L v = Ω² v` gives `A₀ r = jΩ r`, `r = [v; jΩ v]`. -/
@[tmio T, powerlib_foundation] theorem stateMatrix_mulVec_modeVec {L : Matrix n n ℝ} {Ω : ℝ}
    {v : n → ℂ} (hv : Linear.complexify L *ᵥ v = (Ω : ℂ) ^ 2 • v) :
    Linear.complexify (stateMatrix L 0) *ᵥ modeVec Ω v = ((Ω : ℂ) * I) • modeVec Ω v := by
  rw [modeVec, stateMatrix_eig_iff, hv]
  refine ⟨rfl, ?_⟩
  simp [Linear.complexify, mul_pow, I_sq]

/-- Lemma `lem:krein` in the paper: `s = −j rᴴ J r = 2Ω` for `r = [v; jΩ v]`, `‖v‖ = 1`; (H4):
every mode with `Ω > 0` has the same Krein sign. -/
@[tmio T, powerlib_foundation] theorem kreinQ_modeVec (Ω : ℝ) {v : n → ℂ}
    (hv : star v ⬝ᵥ v = 1) : kreinQ (-J n ℂ) (modeVec Ω v) = 2 * Ω := by
  have h : star (modeVec Ω v) ⬝ᵥ (-J n ℂ *ᵥ modeVec Ω v) = ((2 * Ω : ℝ) : ℂ) * I := by
    rw [show -J n ℂ *ᵥ modeVec Ω v = -J n ℂ *ᵥ Sum.elim v (((Ω : ℂ) * I) • v) from rfl,
      star_modeVec_dotProduct_negJ, dotProduct_smul, hv, smul_eq_mul]
    push_cast
    ring
  rw [kreinQ, h, show -I * (((2 * Ω : ℝ) : ℂ) * I) = ((2 * Ω : ℝ) : ℂ) by
    linear_combination (-((2 * Ω : ℝ) : ℂ)) * I_sq, ofReal_re]

/-- The modulated damping `−diag(0, D)` is `J [[0, D], [0, 0]]` (a non-symmetric `P̂`). -/
@[tmio T, powerlib_foundation] theorem damping_eq (D : Matrix n n ℂ) :
    (fromBlocks 0 0 0 (-D) : Matrix (n ⊕ n) (n ⊕ n) ℂ) = -J n ℂ * fromBlocks 0 D 0 0 := by
  rw [negJ_eq, fromBlocks_multiply]
  simp

/-- The damping part of a coefficient of the network modes: `lᴴ (−diag(0, D)) [x; y] =
(j/(2Ω)) vᴴ D y`. -/
@[tmio T, powerlib_foundation] theorem pumpBar_damping {Ω : ℝ} {v : n → ℂ}
    (hv : star v ⬝ᵥ v = 1) (D : Matrix n n ℂ) (x y : n → ℂ) :
    pumpBar (fromBlocks 0 0 0 (-D)) (kreinLeft (-J n ℂ) (modeVec Ω v)) (Sum.elim x y) =
      I / (2 * Ω) * (star v ⬝ᵥ (D *ᵥ y)) := by
  have hJJ : -J n ℂ * -J n ℂ = -1 := by rw [neg_mul_neg, J_squared]
  rw [damping_eq, Krein.pumpBar_kreinLeft hJJ, kreinQ_modeVec Ω hv,
    fromBlocks_mulVec, modeVec, Function.star_sumElim, sumElim_dotProduct_sumElim]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, dotProduct_zero, Sum.elim_comp_inr]
  rw [mul_inv, Complex.inv_I]
  push_cast
  ring

/-- `−(j s)⁻¹ = j/(2Ω)` at `s = 2Ω`. -/
@[tmio T, powerlib_foundation] private theorem neg_inv_I_mul (Ω : ℝ) :
    -(I * ((2 * Ω : ℝ) : ℂ))⁻¹ = I / (2 * Ω) := by
  rw [mul_inv, Complex.inv_I]
  push_cast
  ring

/-- The Krein row `l_mᴴ = r_mᴴ J/(2jΩ_m)` of the mode `r_m = [v_m; jΩ_m v_m]` (`‖v_m‖ = 1`) read
against `[x; y]`: `l_mᴴ [x; y] = (2jΩ_m)⁻¹ (jΩ_m v_mᴴx + v_mᴴy)` (any `Ω_m`). -/
@[tmio T, powerlib_foundation] theorem kreinLeft_modeVec_dotProduct {Ωm : ℝ} {vm : n → ℂ}
    (hvm : star vm ⬝ᵥ vm = 1) (x y : n → ℂ) :
    kreinLeft (-J n ℂ) (modeVec Ωm vm) ⬝ᵥ Sum.elim x y =
      (I * ((2 * Ωm : ℝ) : ℂ))⁻¹ * ((Ωm : ℂ) * I * (star vm ⬝ᵥ x) + star vm ⬝ᵥ y) := by
  rw [kreinLeft, kreinQ_modeVec Ωm hvm, smul_dotProduct, ← dotProduct_mulVec,
    star_modeVec_dotProduct_negJ, smul_eq_mul]

/-- Lemma `lem:paper`, left eigenvectors and their normalization (table `tab:dict`): for
`r_m = [v_m; jΩ_m v_m]` with `‖v_m‖ = 1` and `L` symmetric with `L v_m = Ω_m² v_m`, the row
`l_mᴴ = r_mᴴ J/(2jΩ_m)` (`kreinLeft`, `kreinQ_modeVec`) is a left eigenvector of `A₀` for `jΩ_m`,
and against the modes `r_n`, `r̄_n` of any `v_n`, `Ω_n`:
`l_mᴴ r_n = (Ω_m + Ω_n)/(2Ω_m) v_mᴴ v_n`, `l_mᴴ r̄_n = (Ω_m − Ω_n)/(2Ω_m) v_mᴴ v̄_n`; for an
orthonormal real eigenbasis (the paper's orthogonal `V`) this is `l_mᴴ r_n = δ_mn`,
`l_mᴴ r̄_n = 0`. -/
@[tmio T, powerlib_foundation] theorem kreinLeft_modeVec {L : Matrix n n ℝ} (hL : Lᵀ = L)
    {Ωm : ℝ} {vm : n → ℂ} (hvm : star vm ⬝ᵥ vm = 1)
    (hLm : Linear.complexify L *ᵥ vm = (Ωm : ℂ) ^ 2 • vm) (Ωn : ℝ) (vn : n → ℂ) :
    kreinLeft (-J n ℂ) (modeVec Ωm vm) ᵥ* Linear.complexify (stateMatrix L 0) =
        ((Ωm : ℂ) * I) • kreinLeft (-J n ℂ) (modeVec Ωm vm) ∧
      kreinLeft (-J n ℂ) (modeVec Ωm vm) ⬝ᵥ modeVec Ωn vn =
        (Ωm + Ωn) / (2 * Ωm) * (star vm ⬝ᵥ vn) ∧
      kreinLeft (-J n ℂ) (modeVec Ωm vm) ⬝ᵥ star (modeVec Ωn vn) =
        (Ωm - Ωn) / (2 * Ωm) * (star vm ⬝ᵥ star vn) := by
  have hrow := kreinLeft_modeVec_dotProduct (Ωm := Ωm) hvm
  have hc : ∀ a b x : ℂ, (I * ((2 * Ωm : ℝ) : ℂ))⁻¹ * (a * I * x + b * I * x) =
      (a + b) / (2 * Ωm) * x := by
    intro a b x
    rw [mul_inv, Complex.inv_I]
    push_cast
    linear_combination (-(a + b) / (2 * Ωm) * x) * I_sq
  refine ⟨?_, ?_, ?_⟩
  · have hH : (fromBlocks (Linear.complexify L) 0 0 1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)ᴴ =
        fromBlocks (Linear.complexify L) 0 0 1 := by
      rw [fromBlocks_conjTranspose]
      congr 1
      · ext i j
        have h := congrFun (congrFun hL i) j
        rw [transpose_apply] at h
        simp [Linear.complexify, h]
      · simp
      · simp
      · simp
    have hA : Linear.complexify (stateMatrix L 0) =
        -J n ℂ * fromBlocks (Linear.complexify L) 0 0 1 := by
      rw [complexify_stateMatrix, negJ_eq, fromBlocks_multiply]
      simp
    rw [hA]
    refine Krein.vecMul_kreinLeft negJ_conjTranspose (negJ_mul_self ℂ) hH ?_
    rw [← hA]
    exact stateMatrix_mulVec_modeVec hLm
  · rw [show modeVec Ωn vn = Sum.elim vn (((Ωn : ℂ) * I) • vn) from rfl, hrow,
      dotProduct_smul, smul_eq_mul, hc]
  · rw [show modeVec Ωn vn = Sum.elim vn (((Ωn : ℂ) * I) • vn) from rfl,
      Function.star_sumElim, hrow, star_smul, dotProduct_smul, smul_eq_mul,
      show star ((Ωn : ℂ) * I) = -(Ωn : ℂ) * I by simp, hc, sub_eq_add_neg]

/-! ## Coupling coefficients and the combination products (Lemma `lem:paper`) -/

/-- Lemma `lem:paper`, coupling coefficients: with `l_lᴴ = r_lᴴ J/(2jΩ_l)` and `A₁ = J P̂`,
`g_lm = l_lᴴ A₁ r̄_m = (j/(2Ω_l)) v_lᴴ P v̄_m` and `h_lm = l_lᴴ A₁ r_m = (j/(2Ω_l)) v_lᴴ P v_m`
(any complex `P`, any `v_m`, `Ω_m`). -/
@[tmio T, powerlib_foundation] theorem pump_modeVec {Ωl : ℝ} {vl : n → ℂ}
    (hvl : star vl ⬝ᵥ vl = 1) (P : Matrix n n ℂ) (Ωm : ℝ) (vm : n → ℂ) :
    pump (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωl vl)) (modeVec Ωm vm) =
        I / (2 * Ωl) * (star vl ⬝ᵥ (P *ᵥ star vm)) ∧
      pumpBar (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωl vl)) (modeVec Ωm vm) =
        I / (2 * Ωl) * (star vl ⬝ᵥ (P *ᵥ vm)) := by
  have key : ∀ x y : n → ℂ,
      pumpBar (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωl vl)) (Sum.elim x y) =
        I / (2 * Ωl) * (star vl ⬝ᵥ (P *ᵥ x)) := by
    intro x y
    rw [modMatrix, Krein.pumpBar_kreinLeft (negJ_mul_self ℂ), kreinQ_modeVec Ωl hvl,
      neg_inv_I_mul, star_modeVec_dotProduct_fromBlocks]
  refine ⟨?_, key _ _⟩
  show pumpBar (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωl vl)) (star (modeVec Ωm vm)) = _
  rw [show star (modeVec Ωm vm) = Sum.elim (star vm) (star (((Ωm : ℂ) * I) • vm)) by
    rw [modeVec, Function.star_sumElim], key]

omit [Fintype n] [DecidableEq n] in
@[tmio T, powerlib_foundation] private theorem fromBlocks_map_conj (P : Matrix n n ℂ) :
    (fromBlocks P 0 0 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ).map conj = fromBlocks (P.map conj) 0 0 0 := by
  rw [fromBlocks_map]
  simp

/-- Lemma `lem:paper`, combination products, for complex symmetric `P` (`Pᵀ = P`, the
generalization (H2) of the paper's real `P`): `K⁺_lm = |v_lᵀ P̄ v_m|²/(4Ω_lΩ_m)` and
`K⁻_lm = −|v_lᴴ P v_m|²/(4Ω_lΩ_m)` (`Krein.sumK_kreinLeft`, `Krein.diffK_kreinLeft` with
`s = 2Ω`). For real `P` these are the paper's `|v_mᵀ P v_l|²/(4Ω_lΩ_m)` and
`−|v_mᴴ P v_l|²/(4Ω_lΩ_m)` (symmetry of `P`, `|z̄| = |z|`). -/
@[tmio T, powerlib_foundation] theorem sumK_modeVec {P : Matrix n n ℂ} (hP : Pᵀ = P)
    {Ωl Ωm : ℝ} {vl vm : n → ℂ} (hvl : star vl ⬝ᵥ vl = 1) (hvm : star vm ⬝ᵥ vm = 1) :
    sumK (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωl vl)) (modeVec Ωl vl)
        (kreinLeft (-J n ℂ) (modeVec Ωm vm)) (modeVec Ωm vm) =
        ((‖vl ⬝ᵥ (P.map conj *ᵥ vm)‖ ^ 2 / (4 * Ωl * Ωm) : ℝ) : ℂ) ∧
      diffK (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωl vl)) (modeVec Ωl vl)
        (kreinLeft (-J n ℂ) (modeVec Ωm vm)) (modeVec Ωm vm) =
        ((-(‖star vl ⬝ᵥ (P *ᵥ vm)‖ ^ 2) / (4 * Ωl * Ωm) : ℝ) : ℂ) := by
  have hs : kreinQ (-J n ℂ) (modeVec Ωl vl) * kreinQ (-J n ℂ) (modeVec Ωm vm) =
      4 * Ωl * Ωm := by
    rw [kreinQ_modeVec Ωl hvl, kreinQ_modeVec Ωm hvm]
    ring
  have hm : modeVec Ωm vm = Sum.elim vm (((Ωm : ℂ) * I) • vm) := rfl
  refine ⟨?_, ?_⟩
  · rw [modMatrix, Krein.sumK_kreinLeft (negJ_mul_self ℂ) (fromBlocks_transpose_self hP), hs,
      fromBlocks_map_conj, hm, modeVec_dotProduct_fromBlocks]
  · rw [modMatrix, Krein.diffK_kreinLeft (negJ_mul_self ℂ) negJ_map_conj
      (fromBlocks_transpose_self hP), hs, hm, star_modeVec_dotProduct_fromBlocks]

/-- Appendix B check "`K⁻` 为其相反数": for real symmetric `P` and a real `v_l`,
`K⁻_lm = −K⁺_lm`. -/
@[tmio T, powerlib_foundation] theorem diffK_eq_neg_sumK {P : Matrix n n ℂ} (hP : Pᵀ = P)
    (hPr : P.map conj = P) {Ωl Ωm : ℝ} {vl vm : n → ℂ} (hvl : star vl ⬝ᵥ vl = 1)
    (hvm : star vm ⬝ᵥ vm = 1) (hrl : star vl = vl) :
    diffK (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωl vl)) (modeVec Ωl vl)
        (kreinLeft (-J n ℂ) (modeVec Ωm vm)) (modeVec Ωm vm) =
      -sumK (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωl vl)) (modeVec Ωl vl)
        (kreinLeft (-J n ℂ) (modeVec Ωm vm)) (modeVec Ωm vm) := by
  obtain ⟨h1, h2⟩ := sumK_modeVec hP hvl hvm
  rw [h1, h2, hPr, hrl]
  push_cast
  ring

/-! ## Corollaries for the paper (§4) -/

/-- Corollary `cor:thm1`, the paper's Theorem 1 ((14), (30), (33), (82)) within the undamped
slow flow: for the embedding with `Pᵀ = P` (H1)–(H3) and unit modes, along
`ω_p = Ω_l + Ω_m + a ε` (detuning `Δ = a ε`, `ε ≠ 0`) the sum-type slow flow has a root with
`Re μ > 0` iff `|a| < a_lm = |v_lᵀ P̄ v_m|/(2√(Ω_lΩ_m)) = √K⁺_lm` (`CombinationTongue` (b),
`Combination.undamped_unstable_iff_real`); the equivalence holds without the sign condition (H4)
(both sides are false when `Ω_lΩ_m ≤ 0`). At Floquet level the direction `|a| < a_lm` ⇒
unstable is `CombinationDetuned.paper_thm1_unstable`, and `|a| > a_lm` ⇒ strongly stable
(undamped) is `KreinGroups.paper_thm1_stable`. -/
@[tmio T, powerlib_foundation] theorem sum_tongue {P : Matrix n n ℂ} (hP : Pᵀ = P) {Ωl Ωm : ℝ}
    {vl vm : n → ℂ} (hvl : star vl ⬝ᵥ vl = 1)
    (hvm : star vm ⬝ᵥ vm = 1) {ε : ℝ} (hε : ε ≠ 0) (a : ℝ) :
    (∃ μ, charFun 0 0 (a * ε) (((ε ^ 2 / 4 : ℝ) : ℂ) *
        sumK (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωl vl)) (modeVec Ωl vl)
          (kreinLeft (-J n ℂ) (modeVec Ωm vm)) (modeVec Ωm vm)) μ = 0 ∧ 0 < μ.re) ↔
      |a| < ‖vl ⬝ᵥ (P.map conj *ᵥ vm)‖ / (2 * √(Ωl * Ωm)) := by
  have hsq : √(‖vl ⬝ᵥ (P.map conj *ᵥ vm)‖ ^ 2 / (4 * Ωl * Ωm)) =
      ‖vl ⬝ᵥ (P.map conj *ᵥ vm)‖ / (2 * √(Ωl * Ωm)) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      show 4 * Ωl * Ωm = 2 ^ 2 * (Ωl * Ωm) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [(sumK_modeVec hP hvl hvm).1, Combination.undamped_unstable_iff_real, hsq, abs_mul,
    mul_comm |a|, mul_lt_mul_iff_right₀ (abs_pos.mpr hε)]

/-- Corollary `cor:diff` (paper App. A (73)–(75)): under (H1)–(H4) `K⁻_lm ≤ 0`
(`sumK_modeVec`), so every root of the undamped difference-type slow flow has `Re μ = 0` for
every `ε`, `Δ` (`Krein.selection_same_sign` with `s = 2Ω > 0`): the difference combination is a
false positive at first order (the paper's discriminant (74)–(75) is `μ² = (ε² K⁻ − Δ²)/4 ≤ 0`). -/
@[tmio T, powerlib_foundation] theorem diff_no_tongue {P : Matrix n n ℂ} (hP : Pᵀ = P)
    {Ωl Ωm : ℝ} (hΩl : 0 < Ωl) (hΩm : 0 < Ωm) {vl vm : n → ℂ} (hvl : star vl ⬝ᵥ vl = 1)
    (hvm : star vm ⬝ᵥ vm = 1) (Δ ε : ℝ) {μ : ℂ}
    (h : charFun 0 0 Δ (((ε ^ 2 / 4 : ℝ) : ℂ) *
        diffK (modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωl vl)) (modeVec Ωl vl)
          (kreinLeft (-J n ℂ) (modeVec Ωm vm)) (modeVec Ωm vm)) μ = 0) : μ.re = 0 := by
  have hs : 0 < kreinQ (-J n ℂ) (modeVec Ωl vl) * kreinQ (-J n ℂ) (modeVec Ωm vm) := by
    rw [kreinQ_modeVec Ωl hvl, kreinQ_modeVec Ωm hvm]
    exact mul_pos (mul_pos two_pos hΩl) (mul_pos two_pos hΩm)
  exact (Krein.selection_same_sign (negJ_mul_self ℂ) negJ_map_conj
    (fromBlocks_transpose_self hP) hs Δ ε).2 μ h

/-- Corollary `cor:full` (paper §II (9)–(11)), coefficients: for full-network modulation
`P = L` and `L v_m = Ω_m² v_m`, `g_lm = (jΩ_m²/(2Ω_l)) v_lᴴ v̄_m` and
`h_lm = (jΩ_m²/(2Ω_l)) v_lᴴ v_m`. -/
@[tmio T, powerlib_foundation] theorem full_pump {L : Matrix n n ℝ} {Ωl Ωm : ℝ}
    {vl vm : n → ℂ} (hvl : star vl ⬝ᵥ vl = 1)
    (hLm : Linear.complexify L *ᵥ vm = (Ωm : ℂ) ^ 2 • vm) :
    pump (modMatrix (Linear.complexify L)) (kreinLeft (-J n ℂ) (modeVec Ωl vl))
        (modeVec Ωm vm) = I * Ωm ^ 2 / (2 * Ωl) * (star vl ⬝ᵥ star vm) ∧
      pumpBar (modMatrix (Linear.complexify L)) (kreinLeft (-J n ℂ) (modeVec Ωl vl))
        (modeVec Ωm vm) = I * Ωm ^ 2 / (2 * Ωl) * (star vl ⬝ᵥ vm) := by
  obtain ⟨hg, hh⟩ := pump_modeVec hvl (Linear.complexify L) Ωm vm
  have hstar : Linear.complexify L *ᵥ star vm = (Ωm : ℂ) ^ 2 • star vm := by
    rw [Modal.complexify_mulVec_star, hLm, star_smul]
    simp
  rw [hg, hh, hstar, hLm, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  constructor <;> ring

/-- Corollary `cor:full`, cross terms: for `P = L` (`L` symmetric) and modes with
`Ω_l² ≠ Ω_m²`, `g_lm = h_lm = 0`, hence `K⁺_lm = K⁻_lm = 0`: only the principal resonances
remain and `Ã₁` is block diagonal on the mode pairs (the general-form condition). For a repeated
eigenvalue the same follows from `full_pump` for orthonormal real `v_l`, `v_m`. -/
@[tmio T, powerlib_foundation] theorem full_cross_eq_zero {L : Matrix n n ℝ} (hL : Lᵀ = L)
    {Ωl Ωm : ℝ} {vl vm : n → ℂ} (hvl : star vl ⬝ᵥ vl = 1)
    (hLl : Linear.complexify L *ᵥ vl = (Ωl : ℂ) ^ 2 • vl)
    (hLm : Linear.complexify L *ᵥ vm = (Ωm : ℂ) ^ 2 • vm) (hne : Ωl ^ 2 ≠ Ωm ^ 2) :
    pump (modMatrix (Linear.complexify L)) (kreinLeft (-J n ℂ) (modeVec Ωl vl))
        (modeVec Ωm vm) = 0 ∧
      pumpBar (modMatrix (Linear.complexify L)) (kreinLeft (-J n ℂ) (modeVec Ωl vl))
        (modeVec Ωm vm) = 0 ∧
      sumK (modMatrix (Linear.complexify L)) (kreinLeft (-J n ℂ) (modeVec Ωl vl))
        (modeVec Ωl vl) (kreinLeft (-J n ℂ) (modeVec Ωm vm)) (modeVec Ωm vm) = 0 ∧
      diffK (modMatrix (Linear.complexify L)) (kreinLeft (-J n ℂ) (modeVec Ωl vl))
        (modeVec Ωl vl) (kreinLeft (-J n ℂ) (modeVec Ωm vm)) (modeVec Ωm vm) = 0 := by
  have hstar : ∀ {Ω : ℝ} {v : n → ℂ}, Linear.complexify L *ᵥ v = (Ω : ℂ) ^ 2 • v →
      Linear.complexify L *ᵥ star v = (Ω : ℂ) ^ 2 • star v := by
    intro Ω v hv
    rw [Modal.complexify_mulVec_star, hv, star_smul]
    simp
  have hrow : star vl ᵥ* Linear.complexify L = (Ωl : ℂ) ^ 2 • star vl := by
    rw [← mulVec_transpose, Linear.complexify, ← transpose_map, hL, ← Linear.complexify,
      hstar hLl]
  have hne' : (Ωl : ℂ) ^ 2 ≠ (Ωm : ℂ) ^ 2 := by exact_mod_cast hne
  have h1 := Element.dotProduct_eq_zero_of_eig hrow hLm hne'
  have h2 := Element.dotProduct_eq_zero_of_eig hrow (hstar hLm) hne'
  obtain ⟨hg, hh⟩ := full_pump (Ωl := Ωl) hvl hLm
  rw [h2, mul_zero] at hg
  rw [h1, mul_zero] at hh
  refine ⟨hg, hh, ?_, ?_⟩
  · rw [sumK, hg, zero_mul]
  · rw [diffK, hh, zero_mul]

/-- Corollary `cor:full`, principal resonance: for a real unit eigenvector (`v̄ = v`,
`‖v‖ = 1`, `L v = Ω² v`, `Ω > 0`), `g_mm = jΩ/2`, and the first principal tongue of the undamped
slow flow is `|Δ| < |ε| Ω/2`, i.e. `ω_p = 2Ω ± εΩ/2` (`Combination.sumK_self`,
`Combination.undamped_unstable_iff_real`). -/
@[tmio T, powerlib_foundation] theorem full_principal {L : Matrix n n ℝ} {Ω : ℝ} (hΩ : 0 < Ω)
    {v : n → ℂ} (hreal : star v = v) (hv : star v ⬝ᵥ v = 1)
    (hLv : Linear.complexify L *ᵥ v = (Ω : ℂ) ^ 2 • v) (Δ ε : ℝ) :
    pump (modMatrix (Linear.complexify L)) (kreinLeft (-J n ℂ) (modeVec Ω v)) (modeVec Ω v) =
        I * Ω / 2 ∧
      ((∃ μ, charFun 0 0 Δ (((ε ^ 2 / 4 : ℝ) : ℂ) *
          sumK (modMatrix (Linear.complexify L)) (kreinLeft (-J n ℂ) (modeVec Ω v))
            (modeVec Ω v) (kreinLeft (-J n ℂ) (modeVec Ω v)) (modeVec Ω v)) μ = 0 ∧
          0 < μ.re) ↔ |Δ| < |ε| * (Ω / 2)) := by
  have hg : pump (modMatrix (Linear.complexify L)) (kreinLeft (-J n ℂ) (modeVec Ω v))
      (modeVec Ω v) = I * Ω / 2 := by
    rw [(full_pump hv hLv).1, hreal, show v ⬝ᵥ v = 1 by rwa [hreal] at hv]
    field_simp
  refine ⟨hg, ?_⟩
  rw [Combination.sumK_self, hg, Combination.undamped_unstable_iff_real,
    Real.sqrt_sq (norm_nonneg _)]
  simp [abs_of_pos hΩ]

@[tmio T, powerlib_foundation] private theorem energy_posDef {L : Matrix n n ℝ}
    (hL : L.PosDef) : (fromBlocks L 0 0 1 : Matrix (n ⊕ n) (n ⊕ n) ℝ).PosDef := by
  refine .of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, fromBlocks_conjTranspose, hL.1]
    simp
  · have h : star x ⬝ᵥ (fromBlocks L 0 0 1 *ᵥ x) =
        star (x ∘ Sum.inl) ⬝ᵥ (L *ᵥ (x ∘ Sum.inl)) + star (x ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr) := by
      rw [← Sum.elim_comp_inl_inr x, fromBlocks_mulVec, Function.star_sumElim,
        Sum.elim_comp_inl, Sum.elim_comp_inr]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [h]
    by_cases ha : x ∘ Sum.inl = 0
    · have hb : x ∘ Sum.inr ≠ 0 := fun hb => hx (by
        rw [← Sum.elim_comp_inl_inr x, ha, hb]
        funext i
        cases i <;> rfl)
      have := PosDef.one.dotProduct_mulVec_pos hb
      rw [one_mulVec] at this
      rw [ha]
      simpa using this
    · have hb := (PosDef.one (n := n) (R := ℝ)).posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
      rw [one_mulVec] at hb
      exact add_pos_of_pos_of_nonneg (hL.dotProduct_mulVec_pos ha) hb

/-- Corollary `cor:damp`, the part that is new in the general form: the damping enters `A₀`
itself, `A₀ = (J − R) H` with `R = diag(0, D) ⪰ 0` (G6), and needs no commutation with `L` (the
paper treats only damping commuting with `L`): for `L ≻ 0` (the paper's `L` on `𝟏^⊥`) and any
`D ⪰ 0`, every eigenvalue of `A₀` has `Re μ ≤ 0`, i.e. every mode has `σ_m ≥ 0`
(`PH.phSpectral_re_nonpos`). The thresholds `2σ_m/|g_mm|` and `2√(σ_lσ_m)/(√|K| η)` are then
`CombinationTongue` (d) with these `σ_m` and the coefficients of `stateMatrix L D`. -/
@[tmio T, powerlib_foundation] theorem damped_re_nonpos {L D : Matrix n n ℝ} (hL : L.PosDef)
    (hD : D.PosSemidef) {μ : ℂ} {r : n ⊕ n → ℂ} (hr : r ≠ 0)
    (heig : Linear.complexify (stateMatrix L D) *ᵥ r = μ • r) : μ.re ≤ 0 :=
  PH.phSpectral_re_nonpos (negJ_transpose ℝ) (dampingR_posSemidef hD) (energy_posDef hL) hr heig

/-! ## Element decomposition and equal endpoints (§7) -/

section Edge

variable {β : Type*} [Fintype β] [DecidableEq β]

omit [Fintype β] [DecidableEq β] in
@[tmio T, powerlib_foundation] private theorem incidence_transpose_mulVec (tail head : β → n)
    (x : n → ℂ) (e : β) :
    ((Linear.complexify (Network.signedIncidence tail head))ᵀ *ᵥ x) e =
      x (tail e) - x (head e) := by
  simp only [Network.signedIncidence, mulVec, dotProduct, transpose_apply, map_apply, of_apply,
    map_sub, sub_mul, Finset.sum_sub_distrib]
  simp [apply_ite (algebraMap ℝ ℂ), ite_mul]

/-- §7 "元素分解与端点相等": for an edge Laplacian `P = B diag(w) Bᵀ = Σ_e w_e (e_i − e_k)(e_i − e_k)ᵀ`
(`B` the signed incidence matrix `Network.signedIncidence`, edge `e` from `i = tail e` to
`k = head e`), `xᵀ P y = Σ_e w_e (x_i − x_k)(y_i − y_k)` for complex `x`, `y`; with
`x = v_m`, `y = v_l` this is the paper's `v_mᵀ P v_l`, and an edge whose endpoints carry equal
eigenvector values contributes zero. -/
@[tmio T, powerlib_foundation] theorem edge_bilinear (tail head : β → n) (w : β → ℝ)
    (x y : n → ℂ) :
    x ⬝ᵥ (Linear.complexify (Network.signedIncidence tail head * diagonal w *
        (Network.signedIncidence tail head)ᵀ) *ᵥ y) =
      ∑ e, (w e : ℂ) * (x (tail e) - x (head e)) * (y (tail e) - y (head e)) := by
  rw [Linear.complexify, Matrix.map_mul, Matrix.map_mul, transpose_map,
    diagonal_map (map_zero _), ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal, incidence_transpose_mulVec]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Complex.coe_algebraMap]
  ring

/-- Endpoint equality ("端点相等则舌宽为零", the second kind of false positive): for an edge
Laplacian modulation `P = B diag(w) Bᵀ` and modes `v_l`, `v_m`, if on every modulated edge
(`w_e ≠ 0`) `v_l` or `v_m` takes equal values at the two endpoints, then `K⁺_lm = K⁻_lm = 0`. -/
@[tmio T, powerlib_foundation] theorem edge_sumK_diffK_eq_zero (tail head : β → n) (w : β → ℝ)
    {Ωl Ωm : ℝ} {vl vm : n → ℂ} (hvl : star vl ⬝ᵥ vl = 1) (hvm : star vm ⬝ᵥ vm = 1)
    (hend : ∀ e, w e ≠ 0 → vl (tail e) = vl (head e) ∨ vm (tail e) = vm (head e)) :
    sumK (modMatrix (Linear.complexify (Network.signedIncidence tail head * diagonal w *
        (Network.signedIncidence tail head)ᵀ))) (kreinLeft (-J n ℂ) (modeVec Ωl vl))
        (modeVec Ωl vl) (kreinLeft (-J n ℂ) (modeVec Ωm vm)) (modeVec Ωm vm) = 0 ∧
      diffK (modMatrix (Linear.complexify (Network.signedIncidence tail head * diagonal w *
        (Network.signedIncidence tail head)ᵀ))) (kreinLeft (-J n ℂ) (modeVec Ωl vl))
        (modeVec Ωl vl) (kreinLeft (-J n ℂ) (modeVec Ωm vm)) (modeVec Ωm vm) = 0 := by
  set B := Network.signedIncidence tail head
  have hP : (Linear.complexify (B * diagonal w * Bᵀ))ᵀ =
      Linear.complexify (B * diagonal w * Bᵀ) := by
    rw [Linear.complexify, ← transpose_map, transpose_mul, transpose_mul, transpose_transpose,
      diagonal_transpose, ← Matrix.mul_assoc]
  have hc : (Linear.complexify (B * diagonal w * Bᵀ)).map conj =
      Linear.complexify (B * diagonal w * Bᵀ) := by
    ext i j
    simp [Linear.complexify]
  have hzero : ∀ x y : n → ℂ, (∀ e, w e ≠ 0 → x (tail e) = x (head e) ∨ y (tail e) = y (head e)) →
      x ⬝ᵥ (Linear.complexify (B * diagonal w * Bᵀ) *ᵥ y) = 0 := by
    intro x y hxy
    rw [edge_bilinear]
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases hw : w e = 0
    · simp [hw]
    · rcases hxy e hw with h | h <;> simp [h]
  obtain ⟨h1, h2⟩ := sumK_modeVec hP (Ωl := Ωl) (Ωm := Ωm) hvl hvm
  refine ⟨?_, ?_⟩
  · rw [h1, hc, hzero vl vm hend]
    simp
  · rw [h2, hzero (star vl) vm fun e he => ?_]
    · simp
    · rcases hend e he with h | h
      · left
        simp [h]
      · exact Or.inr h

end Edge

/-! ## The general form and the counterexample -/

/-- (G3)/(G5) as the general form (G1): `A₀ + ε Re{A₁ e} = A₀ + (ε/2)(e A₁ + ē Ā₁)` with
`A₁ = J P̂`, `P̂ = diag(P, 0)` and real `P` is the state matrix of
`φ̈ + D φ̇ + (L + ε Re(e) P) φ = 0`; at `e = e^{jωt}` this is `ε P cos ωt` (the same `ε` on both
sides), and `D ≠ 0` is (G6). -/
@[tmio T, powerlib_foundation] theorem generalForm_eq (L D P : Matrix n n ℝ) (ε : ℝ) (e : ℂ) :
    Linear.complexify (stateMatrix L D) + (ε : ℂ) • ((1 / 2 : ℂ) •
        (e • modMatrix (Linear.complexify P) +
          conj e • (modMatrix (Linear.complexify P)).map conj)) =
      Linear.complexify (stateMatrix (L + (ε * e.re) • P) D) := by
  have hmod : modMatrix (Linear.complexify P) = fromBlocks 0 0 (-Linear.complexify P) 0 := by
    rw [modMatrix, negJ_eq, fromBlocks_multiply]
    simp
  rw [complexify_stateMatrix, complexify_stateMatrix, hmod, fromBlocks_map]
  ext (i | i) (j | j) <;> simp [Linear.complexify]
  rw [Complex.re_eq_add_conj]
  ring

/-- Counterexample: the selection rule needs the symmetry (H2). With the Hamiltonian
`A₀ = J diag(L, I)`, `L = diag(1, 4)` (modes `Ω = 1, 2`, `v = e₀, e₁`, right eigenvectors and
normalized left eigenvectors as in `lem:paper`) and the non-symmetric complex
`P = [[0, 1], [j, 0]]`, `A₁ = J diag(P, 0)`: `K⁺_12 = −j/8` and `K⁻_12 = j/8`, neither real, so
neither the sign rule nor `arg K ∈ {0, π}` holds. -/
@[tmio T, powerlib_foundation] theorem counterexample :
    (stateMatrix (diagonal ![1, 4]) 0)ᵀ * -J (Fin 2) ℝ +
        -J (Fin 2) ℝ * stateMatrix (diagonal ![1, 4]) 0 = 0 ∧
      (!![0, 1; I, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᵀ ≠ !![0, 1; I, 0] ∧
      Linear.complexify (stateMatrix (diagonal ![1, 4]) 0) *ᵥ modeVec 1 (Pi.single 0 1) =
        (((1 : ℝ) : ℂ) * I) • modeVec 1 (Pi.single 0 1) ∧
      Linear.complexify (stateMatrix (diagonal ![1, 4]) 0) *ᵥ modeVec 2 (Pi.single 1 1) =
        (((2 : ℝ) : ℂ) * I) • modeVec 2 (Pi.single 1 1) ∧
      kreinLeft (-J (Fin 2) ℂ) (modeVec 1 (Pi.single 0 1)) ᵥ*
          Linear.complexify (stateMatrix (diagonal ![1, 4]) 0) =
        (((1 : ℝ) : ℂ) * I) • kreinLeft (-J (Fin 2) ℂ) (modeVec 1 (Pi.single 0 1)) ∧
      kreinLeft (-J (Fin 2) ℂ) (modeVec 2 (Pi.single 1 1)) ᵥ*
          Linear.complexify (stateMatrix (diagonal ![1, 4]) 0) =
        (((2 : ℝ) : ℂ) * I) • kreinLeft (-J (Fin 2) ℂ) (modeVec 2 (Pi.single 1 1)) ∧
      kreinLeft (-J (Fin 2) ℂ) (modeVec 1 (Pi.single 0 1)) ⬝ᵥ modeVec 1 (Pi.single 0 1) = 1 ∧
      kreinLeft (-J (Fin 2) ℂ) (modeVec 2 (Pi.single 1 1)) ⬝ᵥ modeVec 2 (Pi.single 1 1) = 1 ∧
      sumK (modMatrix !![0, 1; I, 0]) (kreinLeft (-J (Fin 2) ℂ) (modeVec 1 (Pi.single 0 1)))
          (modeVec 1 (Pi.single 0 1)) (kreinLeft (-J (Fin 2) ℂ) (modeVec 2 (Pi.single 1 1)))
          (modeVec 2 (Pi.single 1 1)) = -I / 8 ∧
      diffK (modMatrix !![0, 1; I, 0]) (kreinLeft (-J (Fin 2) ℂ) (modeVec 1 (Pi.single 0 1)))
          (modeVec 1 (Pi.single 0 1)) (kreinLeft (-J (Fin 2) ℂ) (modeVec 2 (Pi.single 1 1)))
          (modeVec 2 (Pi.single 1 1)) = I / 8 := by
  have hL : (diagonal ![(1 : ℝ), 4])ᵀ = diagonal ![1, 4] := diagonal_transpose _
  have hv1 : star (Pi.single 0 1 : Fin 2 → ℂ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
  have hv2 : star (Pi.single 1 1 : Fin 2 → ℂ) ⬝ᵥ Pi.single 1 1 = 1 := by simp
  have hL1 : Linear.complexify (diagonal ![(1 : ℝ), 4]) *ᵥ Pi.single 0 1 =
      ((1 : ℝ) : ℂ) ^ 2 • (Pi.single 0 1 : Fin 2 → ℂ) := by
    ext i
    fin_cases i <;> simp [Linear.complexify]
  have hL2 : Linear.complexify (diagonal ![(1 : ℝ), 4]) *ᵥ Pi.single 1 1 =
      ((2 : ℝ) : ℂ) ^ 2 • (Pi.single 1 1 : Fin 2 → ℂ) := by
    ext i
    fin_cases i <;> simp [Linear.complexify]
    norm_num
  have hmap : (modMatrix !![0, 1; I, 0]).map conj = modMatrix (!![0, 1; I, 0].map conj) := by
    rw [modMatrix, modMatrix, Matrix.map_mul, negJ_map_conj, fromBlocks_map_conj]
  obtain ⟨hl1, hn1, -⟩ := kreinLeft_modeVec hL hv1 hL1 1 (Pi.single 0 1)
  obtain ⟨hl2, hn2, -⟩ := kreinLeft_modeVec hL hv2 hL2 2 (Pi.single 1 1)
  refine ⟨(stateMatrix_hamiltonian hL (P := 0) (by simp)).1, ?_, stateMatrix_mulVec_modeVec hL1,
    stateMatrix_mulVec_modeVec hL2, hl1, hl2, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg Complex.re (congrFun (congrFun h 0) 1)
    simp at this
  · rw [hn1]
    norm_num
  · rw [hn2]
    norm_num
  · rw [sumK, (pump_modeVec hv1 _ 2 _).1, (pump_modeVec hv2 _ 1 _).1]
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
    linear_combination (I / 8) * I_sq
  · rw [diffK, hmap, (pump_modeVec hv1 _ 2 _).2, (pump_modeVec hv2 _ 1 _).2]
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    linear_combination (-I / 8) * I_sq

/-- Counterexample, modulated damping (the non-conservative modulation of the five-types
document, conclusions 5–6): modulating the damping, `φ̈ + ε cos(ω t) D₁ φ̇ + L φ = 0` with
`D₁ = [[0, 1], [1, 0]]`, gives `A₁ = diag(0, −D₁) = J P̂` with the non-symmetric
`P̂ = [[0, D₁], [0, 0]]`. For the modes of `counterexample` (equal Krein signs `s = 2, 4`),
`K⁺_12 = K⁻_12 = 1/4`: both real and positive, and the difference-type slow flow has the tongue
`|Δ| < |ε|/2` (`Combination.undamped_unstable_iff_real`), against the selection rule. -/
@[tmio T, powerlib_foundation] theorem damping_counterexample (Δ ε : ℝ) :
    sumK (fromBlocks 0 0 0 (-!![0, 1; 1, 0])) (kreinLeft (-J (Fin 2) ℂ) (modeVec 1 (Pi.single 0 1)))
          (modeVec 1 (Pi.single 0 1)) (kreinLeft (-J (Fin 2) ℂ) (modeVec 2 (Pi.single 1 1)))
          (modeVec 2 (Pi.single 1 1)) = 1 / 4 ∧
      diffK (fromBlocks 0 0 0 (-!![0, 1; 1, 0]))
          (kreinLeft (-J (Fin 2) ℂ) (modeVec 1 (Pi.single 0 1)))
          (modeVec 1 (Pi.single 0 1)) (kreinLeft (-J (Fin 2) ℂ) (modeVec 2 (Pi.single 1 1)))
          (modeVec 2 (Pi.single 1 1)) = 1 / 4 ∧
      ((∃ μ, charFun 0 0 Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * diffK (fromBlocks 0 0 0 (-!![0, 1; 1, 0]))
          (kreinLeft (-J (Fin 2) ℂ) (modeVec 1 (Pi.single 0 1)))
          (modeVec 1 (Pi.single 0 1)) (kreinLeft (-J (Fin 2) ℂ) (modeVec 2 (Pi.single 1 1)))
          (modeVec 2 (Pi.single 1 1))) μ = 0 ∧ 0 < μ.re) ↔ |Δ| < |ε| * (1 / 2)) := by
  have hA : (fromBlocks 0 0 0 (-!![0, 1; 1, 0]) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      -J (Fin 2) ℂ * fromBlocks 0 !![0, 1; 1, 0] 0 0 := by
    rw [negJ_eq, fromBlocks_multiply]
    simp
  have hAc : (fromBlocks 0 0 0 (-!![0, 1; 1, 0]) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).map
      conj = fromBlocks 0 0 0 (-!![0, 1; 1, 0]) := by
    rw [fromBlocks_map]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  have key : ∀ (Ω : ℝ) (v : Fin 2 → ℂ), star v ⬝ᵥ v = 1 → ∀ r : Fin 2 ⊕ Fin 2 → ℂ,
      pumpBar (fromBlocks 0 0 0 (-!![0, 1; 1, 0])) (kreinLeft (-J (Fin 2) ℂ) (modeVec Ω v)) r =
        I / (2 * Ω) * (star v ⬝ᵥ (!![0, 1; 1, 0] *ᵥ (r ∘ Sum.inr))) := by
    intro Ω v hv r
    conv_lhs => rw [← Sum.elim_comp_inl_inr r]
    rw [hA, Krein.pumpBar_kreinLeft (negJ_mul_self ℂ), kreinQ_modeVec Ω hv, neg_inv_I_mul,
      fromBlocks_mulVec, modeVec, Function.star_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr,
      sumElim_dotProduct_sumElim]
    simp
  have key' : ∀ (Ω : ℝ) (v : Fin 2 → ℂ), star v ⬝ᵥ v = 1 → ∀ r : Fin 2 ⊕ Fin 2 → ℂ,
      pump (fromBlocks 0 0 0 (-!![0, 1; 1, 0])) (kreinLeft (-J (Fin 2) ℂ) (modeVec Ω v)) r =
        I / (2 * Ω) * (star v ⬝ᵥ (!![0, 1; 1, 0] *ᵥ (star r ∘ Sum.inr))) :=
    fun Ω v hv r => key Ω v hv (star r)
  have hv1 : star (Pi.single 0 1 : Fin 2 → ℂ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
  have hv2 : star (Pi.single 1 1 : Fin 2 → ℂ) ⬝ᵥ Pi.single 1 1 = 1 := by simp
  have hd : diffK (fromBlocks 0 0 0 (-!![0, 1; 1, 0]))
      (kreinLeft (-J (Fin 2) ℂ) (modeVec 1 (Pi.single 0 1))) (modeVec 1 (Pi.single 0 1))
      (kreinLeft (-J (Fin 2) ℂ) (modeVec 2 (Pi.single 1 1))) (modeVec 2 (Pi.single 1 1)) =
      ((1 / 4 : ℝ) : ℂ) := by
    rw [diffK, hAc, key 1 _ hv1, key 2 _ hv2]
    simp [modeVec, dotProduct, mulVec, Fin.sum_univ_two]
    linear_combination ((I ^ 2 - 1) / 4) * I_sq
  refine ⟨?_, by rw [hd]; norm_num, ?_⟩
  · rw [sumK, key' 1 _ hv1, key' 2 _ hv2]
    simp [modeVec, dotProduct, mulVec, Fin.sum_univ_two]
    rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
    linear_combination ((I ^ 2 - 1) / 4) * I_sq
  · rw [hd, Combination.undamped_unstable_iff_real,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end powerlib.ParametricResonance.NetworkOscillator
