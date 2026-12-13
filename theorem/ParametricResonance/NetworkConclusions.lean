import theorem.ParametricResonance.NetworkOscillator

/-! # General periodic pumping, the unstable mode, and the conclusions table of the network paper

Two remaining statements of the network document in the general form: a general periodic
modulation `f(t) = f₀ + Σ_k 2 Re{f_k e^{jkω t}}` of the paper's model is the general form with
one modulation matrix `A₁^{(k)} = 2 f_k J P̂` per harmonic, and the `k`-th harmonic drives the
resonance `kω_p ≈ Ω_l + Ω_m` with the coefficient `K^{(k)} = |2f_k|² K⁺`; and the unstable
eigenvector of the slow flow, mapped back through the rotating frame, is a solution of the
resonant modal pair with growth `e^{Re μ t}` in `span{r_l, r̄_m}` and frequencies summing to
`ω_p`. The docstring closes with the table `tab:concl` read against the library.

Model boundary.
* (G2): the paper's model `φ̈ + D φ̇ + (L + ε f(t) P) φ = 0` (`NetworkOscillator.stateMatrix`,
  `NetworkOscillator.modMatrix`, real `L`, `D`, `P`) with a finite trigonometric polynomial
  `f = f₀ + Σ_{k∈s} 2 Re{f_k e^k}` evaluated at `e = e^{jω t}` (any complex `e`, any finite set
  `s` of harmonics, complex `f_k`); infinite Fourier series and their convergence are not
  treated. The resonance of the `k`-th harmonic is the sum-type slow flow of
  `CombinationTongue.lean` with `A₁ = A₁^{(k)}` and detuning `Δ = kω_p − Ω_l − Ω_m`; the averaging
  that isolates one harmonic, and its Floquet-level justification for general continuous periodic
  modulations, are `CombinationAveraging` (`slowAvg`, `modal_stable`, `modal_unstable`).
* §9 (paper Appendix C): exact statements about the slow flow `M` of `CombinationTongue.lean`
  (`slowMatrix`, any `σ_l`, `σ_m`, `Δ`, `ε`, complex `c₁`, `c₂`) and its rotating frame
  (`Combination.sum_frame_iff`); the modal amplitudes `a_l`, `ā_m` multiply `r_l`, `r̄_m`, so the
  leading-order state `a_l r_l + ā_m r̄_m + c.c.` lies in `span{r_l, r̄_m}` and its conjugate.
  At Floquet level, for a simple root, the normalized unstable Floquet eigenvector converges to
  the line of `α r_l + β r̄_m` at the rate `√ε` (`CombinationDetuned.paper_unstable_mode`); its
  time profile needs `‖Φ_ε(t, 0) − e^{tA₀}‖ ≤ Cε`, not stated (`CombinationDetuned`). Not
  formalized: the comparison with the numerical monodromy matrix of a 64-node ring (paper
  Fig. 10, called "qualitatively similar"), which is numerical evidence.

Source: "网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05) §1.1 (G2)
`eq:Gk` and §1.2 the sentence "一般周期 `f = f₀ + Σ 2Re{f_k e^{jkωt}}` 时 `A₁^{(k)} = 2f_k J P̂`，
`f₀` 并入 `L`"; §9 (the unstable mode, paper Appendix C); §10 table `tab:concl`. It restates
Chikmagalur & Bamieh, arXiv:2406.11117v1, eqs. (4)–(5) (general periodic `f`), Appendix C and
Fig. 10 (the unstable mode), §V (conclusions).

Results.
* (G2): `harmonics_eq` — `A₀(L + ε f₀ P) + Σ_k ε Re{A₁^{(k)} e^k}` with `A₁^{(k)} = 2 f_k J P̂` is
  the state matrix of `L + ε f P`, `f = f₀ + Σ_k 2 Re{f_k e^k}` (the constant part merges into
  `L`); `harmonic_tongue` — with `A₁^{(k)}`, the undamped sum-type slow flow along `Δ = a ε` is
  unstable iff `|a| < 2|f_k| a_lm`, `a_lm = |v_lᵀ P̄ v_m|/(2√(Ω_lΩ_m))`
  (`Combination.sumK_smul_matrix`: `K^{(k)} = |2f_k|² K⁺`).
* §9: `unstable_mode` — if `M (α, β) = μ (α, β)`, then `a_l(t) = α e^{(μ + j(Ω_l + Δ/2))t}`,
  `ā_m(t) = β e^{(μ − j(Ω_m + Δ/2))t}` solve the resonant modal pair of the sum resonance at
  `ω_p = Ω_l + Ω_m + Δ` exactly (the slow-flow solution `e^{μt}(α, β)` mapped through the frame),
  and `a_l(t) = e^{Re μ t} α e^{jν₁t}`, `ā_m(t) = e^{Re μ t} β e^{−jν₂t}` with
  `ν₁ = Ω_l + Δ/2 + Im μ`, `ν₂ = Ω_m + Δ/2 − Im μ`, so `ν₁ + ν₂ = Ω_l + Ω_m + Δ = ω_p`;
  `unstable_im_eq_zero` — for the undamped flow with real `K` (the paper's case) an unstable
  root has `Im μ = 0`, so `ν₁ = Ω_l + Δ/2`, `ν₂ = Ω_m + Δ/2` as written in the source.
* Table `tab:concl`, row by row (general-form statement; condition for the paper's version):
  - "临界频率是两个自然频率之和": frame `Combination.sum_frame_iff`; tongue only for `K⁺ ≠ 0`
    (`Combination.undamped_unstable_iff`, `Combination.charFun_hurwitz_of_norm_add_re_eq_zero`);
    the difference threshold `∝ 1/η` is `Combination.tipEps_eq`; under (H1)–(H4) `η = 0`
    for the difference (`Combination.efficiency_eq_zero_iff`, `NetworkOscillator.diff_no_tongue`).
    At Floquet level: `CombinationDetuned.paper_thm1_unstable` (`|a| < a_lm` ⇒ unstable) and
    `KreinGroups.paper_thm1_stable` (undamped, `|a| > a_lm` ⇒ all multipliers on the unit circle
    and bounded powers, under a non-resonance on the sums `Ω_k + Ω_k'`). At `|a| = a_lm` the
    slow flow is nilpotent (`AveragingUndecided.paper_boundary_nilpotent`) and first-order data
    does not decide (`AveragingUndecided.undecided`). A
    sum collision of opposite Krein signs is destabilized by the explicit symmetric modulation
    `P̂ = r_l r_mᵀ + r_m r_lᵀ` (`CombinationAveraging.krein_sum_unstable_explicit`). At second
    order (`2ω_p ≈ Ω_m + Ω_m`) there is the tongue at `ω_p ≈ Ω_m` of half-width `a₂(m)ε²`,
    centred at `Ω_m − ε²s(m)`, with contributions of every mode coupled to `m`:
    `NetworkSecondTongue.network_tongue_unstable`, `network_tongue_stable` (undamped); for one
    node `SecondTongue.mathieu_tongue_unstable`, `mathieu_tongue_elliptic`.
  - "舌宽由特征向量决定，端点相等时为零": width `√|K|` (`Combination.undamped_unstable_iff_real`),
    threshold (`Combination.tipEps_eq`), `K = 0` iff a direction is not excited
    (`Combination.sumK_eq_zero_iff`, `Combination.dotProduct_eq_zero_iff_not_excited`); the two
    directions coincide under (H1)–(H3) (`Krein.norm_pump_kreinLeft`); equal endpoints
    (`NetworkOscillator.edge_sumK_diffK_eq_zero`).
  - "重特征值使舌变宽": `ModeCluster` (`eigen_of_cluster`, `eigen_cluster_cases`,
    `cluster_unstable_iff`; under (H1)–(H4) `eig_smul_mul_conjTranspose`, `cluster_tongue_paper`).
    At Floquet level, clusters of any dimension: `KreinGroupsDamped.paper_cluster_tongue`
    (undamped, `|a| < a_lm = ‖Q‖₂/(2√(Ω_lΩ_m))` ⇒ unstable), `paper_cluster_unstable`,
    `paper_cluster_stable` (damped with any `D̂ ⪰ 0`, damping blocks `V_lᵀ D̂ V_l/2`, cluster
    slow flow Hurwitz ⇒ `|μ| < 1`) and `paper_cluster_elliptic` (undamped, simple imaginary
    spectrum ⇒ multipliers on the unit circle). A repeated imaginary eigenvalue of the cluster
    block (at `|s| = a_lm` a nonzero nilpotent part, `AveragingUndecided.paper_cluster_boundary`)
    is not decided by first-order data (`AveragingUndecided.undecided`).
  - "舌宽随调制边数增大、随网络规模减小，与连通度关系不大": `IdenticalNetwork` (`pump_kronecker`,
    `ring_network_factor`, `ring_network_factor_le`, `ring_cluster_tongue`; `M` edges:
    `ring_edges_slope`, `ringEdgeSlope_even`, `ringEdgeSlope_odd_ge`, corrected for odd `N` by
    `ring_edges_counterexample`; torus: `torus_network_factor_bounds`, `torus_cluster_norm`,
    `torus_eigenspace` (multiplicity exactly `2^d` iff every mode with the same cosine sum is a
    flip), `torus_cluster_tongue` (slope `2^d` times the single-mode slope), and for any family
    of flips `torus_flips_norm`, `torus_flips_eigenspace`, `torus_flips_tongue`; with
    `h = #{i : 2l_i = N_i}` the distinct flips number `2^{d−h}`
    (`TorusCluster.torus_half_flips`, `torus_half_cluster_tongue`); the precise content of
    "与连通度关系不大" is in the `Corrections.` of `IdenticalNetwork`).
  - "一般周期调制": `harmonics_eq`, `harmonic_tongue` (no extra condition).
  - "差频不会共振": `Krein.diffK_kreinLeft`, `Krein.selection_same_sign`,
    `NetworkOscillator.diff_no_tongue` ((H1)–(H3) and equal Krein signs). At Floquet level:
    `CombinationAveraging.krein_diff_stable` (any positive damping) and
    `KreinStrongStability.krein_strong_stable` (undamped, two colliding modes; strong stability),
    `KreinGroups.krein_strong_stable_modes` (any number of modes) and
    `KreinGroups.paper_strong_stable` (the undamped `n`-node network away from sum resonances,
    every `P`, every pump offset).
  - "阻尼": damping in `A₀` (`NetworkOscillator.stateMatrix_eig_iff`,
    `NetworkOscillator.damped_re_nonpos`), tip (G12) (`Combination.charFun_tip`), no commutation.
    At Floquet level, damping `εD̂` of the `n`-node network, not commuting with `L`:
    `KreinGroupsDamped.paper_damped_stable` (damped slow flow Hurwitz and every other mode
    damped ⇒ `|μ| < 1`) and `KreinGroupsDamped.paper_damped_unstable`, with
    `σ_k = v_kᵀD̂v_k/2`; the generic multi-group theorem is
    `KreinGroupsDamped.floquet_classes_hurwitz`. Damping `ε²D̂` in the second tongue of a mode
    `m`: the tongue is `|a + s(m)| < √(a₂(m)² − (d_mm/2)²)`, and outside it every `|μ| < 1`
    when every `d_kk > 0` (`NetworkSecondTongue.network_tongue_unstable`,
    `NetworkSecondTongue.network_tongue_damped`; one node: `SecondTongue.mathieu_tongue_damped`).
  - "不稳定模态在两个临界特征向量张成的空间内": `unstable_mode` (no extra condition); at Floquet
    level `CombinationDetuned.paper_unstable_mode` (a simple root of the slow flow).

Corrections.
* §9 omits `Im μ`: the leading term is `Re{α r_l e^{jν₁t} + β r̄_m e^{−jν₂t}} e^{Re μ t}` with
  `ν₁ = Ω_l + Δ/2 + Im μ`, `ν₂ = Ω_m + Δ/2 − Im μ` (`unstable_mode`); the source's
  `Ω_l + Δ/2`, `Ω_m + Δ/2` are exact when `Im μ = 0`, in particular for the undamped flow with
  real `K` (`unstable_im_eq_zero`), but with damping `σ_l ≠ σ_m` or complex `K` both frequencies
  shift by `± Im μ`. The conclusion "frequencies summing to `ω_p`" holds in all cases.
* (G2) holds as stated; precision: it is an identity of the state matrices at each time
  (`e = e^{jωt}`), and the coefficient of the `k`-th harmonic resonance is `K⁺` of `A₁^{(k)}`,
  `|2f_k|²` times that of `J P̂`.

Family and connection conclusions.
* No engineering model family and no connection: the paper's network oscillator under periodic
  modulation and the generic slow flow (foundation).
-/

noncomputable section
namespace powerlib.ParametricResonance.NetworkConclusions

open Matrix Complex ComplexConjugate
open Combination (sumK charFun slowMatrix)
open NetworkOscillator (stateMatrix modMatrix modeVec)
open Krein (kreinLeft)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- (G2) for the paper's model: with `f = f₀ + Σ_{k∈s} 2 Re{f_k e^k}` (`e = e^{jωt}`),
`A₀(L + ε f₀ P) + Σ_k ε Re{A₁^{(k)} e^k}` with `A₁^{(k)} = 2 f_k J P̂` is the state matrix of
`L + ε f P`: one modulation matrix per harmonic, and `f₀` merges into `L`. -/
@[tmio T, powerlib_foundation] theorem harmonics_eq (L D P : Matrix n n ℝ) (ε f₀ : ℝ) (f : ℕ → ℂ)
    (s : Finset ℕ) (e : ℂ) :
    Linear.complexify (stateMatrix (L + (ε * f₀) • P) D) +
        ∑ k ∈ s, (ε : ℂ) • ((1 / 2 : ℂ) •
          (e ^ k • ((2 * f k) • modMatrix (Linear.complexify P)) +
            conj (e ^ k) • ((2 * f k) • modMatrix (Linear.complexify P)).map conj)) =
      Linear.complexify (stateMatrix (L + (ε * (f₀ + ∑ k ∈ s, 2 * (f k * e ^ k).re)) • P) D) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_left_comm, ih, add_comm]
    have hT : e ^ a • ((2 * f a) • modMatrix (Linear.complexify P)) +
        conj (e ^ a) • ((2 * f a) • modMatrix (Linear.complexify P)).map conj =
        (2 * f a * e ^ a) • modMatrix (Linear.complexify P) +
          conj (2 * f a * e ^ a) • (modMatrix (Linear.complexify P)).map conj := by
      rw [smul_smul, mul_comm (e ^ a)]
      congr 1
      ext i j
      simp only [Matrix.smul_apply, map_apply, smul_eq_mul, map_mul]
      ring
    rw [hT, NetworkOscillator.generalForm_eq, Finset.sum_insert ha, add_assoc, ← add_smul]
    congr 3
    simp only [mul_re, mul_im, re_ofNat, im_ofNat, zero_mul, sub_zero, add_zero]
    congr 1
    ring

/-- The `k`-th harmonic `A₁^{(k)} = 2 f_k J P̂` drives the sum resonance `kω_p ≈ Ω_l + Ω_m`: along
`Δ = kω_p − Ω_l − Ω_m = a ε` the undamped slow flow is unstable iff `|a| < 2|f_k| a_lm`, where
`a_lm = |v_lᵀ P̄ v_m|/(2√(Ω_lΩ_m))` is the slope of `NetworkOscillator.sum_tongue`. -/
@[tmio T, powerlib_foundation] theorem harmonic_tongue {P : Matrix n n ℂ} (hP : Pᵀ = P) {Ωl Ωm : ℝ}
    {vl vm : n → ℂ} (hvl : star vl ⬝ᵥ vl = 1) (hvm : star vm ⬝ᵥ vm = 1) {ε : ℝ} (hε : ε ≠ 0)
    (fk : ℂ) (a : ℝ) :
    (∃ μ, charFun 0 0 (a * ε) (((ε ^ 2 / 4 : ℝ) : ℂ) *
        sumK ((2 * fk) • modMatrix P) (kreinLeft (-J n ℂ) (modeVec Ωl vl)) (modeVec Ωl vl)
          (kreinLeft (-J n ℂ) (modeVec Ωm vm)) (modeVec Ωm vm)) μ = 0 ∧ 0 < μ.re) ↔
      |a| < 2 * ‖fk‖ * (‖vl ⬝ᵥ (P.map conj *ᵥ vm)‖ / (2 * √(Ωl * Ωm))) := by
  have hsq : √(‖2 * fk‖ ^ 2 * (‖vl ⬝ᵥ (P.map conj *ᵥ vm)‖ ^ 2 / (4 * Ωl * Ωm))) =
      2 * ‖fk‖ * (‖vl ⬝ᵥ (P.map conj *ᵥ vm)‖ / (2 * √(Ωl * Ωm))) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), norm_mul, Complex.norm_two,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      show 4 * Ωl * Ωm = 2 ^ 2 * (Ωl * Ωm) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [Combination.sumK_smul_matrix, (NetworkOscillator.sumK_modeVec hP hvl hvm).1,
    ← Complex.ofReal_mul, Combination.undamped_unstable_iff_real, hsq, abs_mul, mul_comm |a|,
    mul_lt_mul_iff_right₀ (abs_pos.mpr hε)]

/-- §9 (paper Appendix C): an eigenvector `(α, β)` of the slow flow `M` for `μ`, mapped through the
rotating frame of the sum resonance at `ω_p = Ω_l + Ω_m + Δ`, gives the exact solution
`a_l = α e^{(μ + j(Ω_l + Δ/2))t}`, `ā_m = β e^{(μ − j(Ω_m + Δ/2))t}` of the resonant modal pair;
its frequency content is `e^{Re μ t} e^{jν₁t}`, `e^{Re μ t} e^{−jν₂t}` with `ν₁ = Ω_l + Δ/2 + Im μ`,
`ν₂ = Ω_m + Δ/2 − Im μ`, `ν₁ + ν₂ = ω_p`. -/
@[tmio T, powerlib_foundation] theorem unstable_mode (σl σm Ωl Ωm Δ ε : ℝ) (c₁ c₂ μ α β : ℂ)
    (h : slowMatrix σl σm Δ ε c₁ c₂ *ᵥ ![α, β] = μ • ![α, β]) :
    ((∀ t : ℝ, HasDerivAt (fun s : ℝ => α * exp (↑s * (μ + ((Ωl + Δ / 2 : ℝ) : ℂ) * I)))
          ((-(σl : ℂ) + Ωl * I) * (α * exp (↑t * (μ + ((Ωl + Δ / 2 : ℝ) : ℂ) * I))) +
            ε * c₁ / 2 * exp (↑t * (((Ωl + Ωm + Δ : ℝ) : ℂ) * I)) *
              (β * exp (↑t * (μ - ((Ωm + Δ / 2 : ℝ) : ℂ) * I)))) t) ∧
        ∀ t : ℝ, HasDerivAt (fun s : ℝ => β * exp (↑s * (μ - ((Ωm + Δ / 2 : ℝ) : ℂ) * I)))
          ((-(σm : ℂ) - Ωm * I) * (β * exp (↑t * (μ - ((Ωm + Δ / 2 : ℝ) : ℂ) * I))) +
            ε * c₂ / 2 * exp (-(↑t * (((Ωl + Ωm + Δ : ℝ) : ℂ) * I))) *
              (α * exp (↑t * (μ + ((Ωl + Δ / 2 : ℝ) : ℂ) * I)))) t) ∧
      ∀ t : ℝ, α * exp (↑t * (μ + ((Ωl + Δ / 2 : ℝ) : ℂ) * I)) =
          (Real.exp (μ.re * t) : ℂ) * (α * exp (((Ωl + Δ / 2 + μ.im) * t : ℝ) * I)) ∧
        β * exp (↑t * (μ - ((Ωm + Δ / 2 : ℝ) : ℂ) * I)) =
          (Real.exp (μ.re * t) : ℂ) * (β * exp (-(((Ωm + Δ / 2 - μ.im) * t : ℝ) * I))) := by
  refine ⟨(Combination.sum_frame_iff σl σm Ωl Ωm Δ ε c₁ c₂ _ _).mpr fun t => ?_, fun t => ?_⟩
  · have e1 : ∀ s : ℝ, exp (-(↑s * (((Ωl + Δ / 2 : ℝ) : ℂ) * I))) *
        (α * exp (↑s * (μ + ((Ωl + Δ / 2 : ℝ) : ℂ) * I))) = exp (↑s * μ) * α := fun s => by
      rw [mul_left_comm, ← Complex.exp_add]
      ring_nf
    have e2 : ∀ s : ℝ, exp (↑s * (((Ωm + Δ / 2 : ℝ) : ℂ) * I)) *
        (β * exp (↑s * (μ - ((Ωm + Δ / 2 : ℝ) : ℂ) * I))) = exp (↑s * μ) * β := fun s => by
      rw [mul_left_comm, ← Complex.exp_add]
      ring_nf
    have hf : ∀ s : ℝ, ![exp (-(↑s * (((Ωl + Δ / 2 : ℝ) : ℂ) * I))) *
        (α * exp (↑s * (μ + ((Ωl + Δ / 2 : ℝ) : ℂ) * I))),
        exp (↑s * (((Ωm + Δ / 2 : ℝ) : ℂ) * I)) *
          (β * exp (↑s * (μ - ((Ωm + Δ / 2 : ℝ) : ℂ) * I)))] = exp (↑s * μ) • ![α, β] := by
      intro s
      rw [e1, e2]
      ext i
      fin_cases i <;> simp
    simp only [hf]
    have he : HasDerivAt (fun s : ℝ => exp (↑s * μ)) (μ * exp (↑t * μ)) t := by
      have h0 := (((hasDerivAt_id (t : ℂ)).mul_const μ).cexp).comp_ofReal
      simpa [mul_comm] using h0
    convert he.smul_const ![α, β] using 1
    rw [mulVec_smul, h, smul_smul, mul_comm]
  · have hμ : μ = (μ.re : ℂ) + (μ.im : ℂ) * I := (Complex.re_add_im μ).symm
    constructor
    · rw [Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
      congr 2
      conv_lhs => rw [hμ]
      push_cast
      ring
    · rw [Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
      congr 2
      conv_lhs => rw [hμ]
      push_cast
      ring

/-- In the undamped slow flow with real `K` an unstable root is real: `Re μ > 0 ⇒ Im μ = 0`. -/
@[tmio T, powerlib_foundation] theorem unstable_im_eq_zero {Δ ε κ : ℝ} {μ : ℂ}
    (h : charFun 0 0 Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * κ) μ = 0) (hre : 0 < μ.re) : μ.im = 0 := by
  rw [Combination.charFun_undamped_iff] at h
  have him := congrArg Complex.im h
  simp only [sq, mul_im] at him
  norm_num at him
  have h2 : μ.re * μ.im = 0 := by linear_combination him / 2
  exact (mul_eq_zero.mp h2).resolve_left hre.ne'

end powerlib.ParametricResonance.NetworkConclusions
