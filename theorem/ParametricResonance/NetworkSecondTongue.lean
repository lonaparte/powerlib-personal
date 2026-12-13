import theorem.ParametricResonance.SecondTongue

/-! # The second tongue of a mode inside the network

The second parametric tongue of a principal mode `m` of the Chikmagalur–Bamieh network
`φ̈ + ε²D̂φ̇ + (L + εP cos ω_p t)φ = 0`, pumped at `ω_p = Ω_m + ε²a`, at Floquet level, with the
other modes present. `SecondTongue` treats the network with one node. Here the pair `jΩ_m`,
`−jΩ_m` (multiplier `1`) is reduced inside the whole network with the cluster reduction at
separation `ε²` (`cluster_family`, built on `SecondOrderAveraging.Data.cluster_reduce`), the
second-order slow flow on the pair is computed with the couplings through every other mode, and the
remaining block is controlled: by the second-order slow flow and the damping (damped case), or by
the Krein form (undamped case).

The pair block is (`netData_Nhat_pair`)
`N̂₁₁ = tongueN b c σ̂ = [[−jb − σ̂, −jc], [jc, jb − σ̂]]`, `b = a + s(m)`, `c = a₂(m)`,
`σ̂ = d_mm/2`, with the centre shift and the half-width (`secondShift`, `secondHalfWidth`)
`s(m) = Σ_l p_ml²(2Ω_m² − Ω_l²)/(4Ω_mΩ_l²(4Ω_m² − Ω_l²))`, `a₂(m) = Σ_l p_ml²/(8Ω_mΩ_l²)`,
`p_kl = v_kᵀPv_l`, `d_kl = v_kᵀD̂v_l`. The term `l = m` is the Mathieu value
(`p_mm²/(12Ω_m³)`, `p_mm²/(8Ω_m³)`); every other mode `l` adds its second-order coupling through
`l`. On the other modes the real part of `N̂` is `−d_zz/2` (`netData_Nhat_rest`), and `N̂`
vanishes between modes with different multipliers (`Nhat_eq_zero`). In `ω_p` the tongue is
`Ω_m − ε²s(m) ± ε²√(a₂(m)² − (d_mm/2)²)`.

Model boundary.
* System: `physJ (stateMatrix L 0) 0 (modMatrix P) (fun _ _ => [[0, 0], [0, −D̂]]) ω_p ε`, any
  finite node type `n`; `L` real symmetric with a real orthonormal eigenbasis `L v_k = Ω_k² v_k`,
  `Ω_k > 0` (the drift mode is excluded, as in `KreinGroups.network_frame`); `P` complex with
  `Pᵀ = P` and real entries (`P̄ = P`); `D̂` any real `n × n` matrix (it need not commute with
  `L`), entering at order `ε²` (the order of the second tongue; damping of order one or `ε` is
  `KreinGroupsDamped`).
* Non-resonance, with `T = 2π/Ω_m`: (N1) `Ω_k ± Ω_l ≠ Ω_m` for all `k`, `l` (no first-order
  resonance at the pump: `M̂ = 0` and the denominators of `S₂` do not vanish; it excludes
  `Ω_l = 2Ω_m`); (N2) `e^{jΩ_k T} ≠ 1` for `k ≠ m` (only the pair has multiplier `1`); (N3), for
  the damped and the undamped stable statements, `e^{j(Ω_k + Ω_l)T} ≠ 1` and, for `k ≠ l`,
  `e^{j(Ω_k − Ω_l)T} ≠ 1` (`k`, `l ≠ m`): the other multipliers are distinct, so each of them is
  a definite Krein class of one mode.
* Uniformity: the reduction (`network_pair`), the unstable and the damped statements hold with one
  `ε₀` for a compact set `K` of detunings `a` away from the boundary; the undamped stable statement
  is pointwise in `a` (its `ε₀` depends on `a`).
* Undamped stability is the Hamiltonian kind: the monodromy preserves the Krein form
  `diag(±2Ω_k)` (`KreinStrongStability.monodromy_preserves`); the other modes are definite
  singleton classes (`KreinGroups.pow_bounded_near_class`); the pair is an indefinite class whose
  two multipliers `1 + Tε²y₁,₂` have imaginary parts of opposite sign and are separated from the
  rest (`KreinGroups.pair_block_bounded`); the two give bounded powers
  (`KreinGroups.pow_bounded_of_near_basis`) and multipliers on the unit circle. Damped stability
  is `|μ| < 1` for every multiplier.
* The boundaries `(a + s(m))² + (d_mm/2)² = a₂(m)²` (and, undamped, `|a + s(m)| = a₂(m)`): a double
  root of `N̂₁₁`, not decided by the second-order data (`AveragingUndecided.undecided`); nothing
  is claimed there. Tongues of order `n ≥ 3` are not formalized.

Source: "网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05) §3, the paragraph
on higher tongues ("高阶舌 …来自 n 阶平均，本文不展开"), §4, the paragraphs after Corollary
`cor:thm1` ("二阶舌在 `ω = Ω_j`"; "高阶舌宽度为 `O(εⁿ)`"), and the caption of Figure `fig:tri`
(the narrow tongues near `ω_p ≈ 1`–`2` are higher-order tongues). It restates Chikmagalur &
Bamieh, arXiv:2406.11117v1, §I-B (the `n`-th tongue has width `∼ εⁿ`) and §II (second tongue at
`ω = Ω_j`).

Results.
* Clusters at separation `ε²`: `exists_near_diagonal` (an eigenvalue lies within
  `‖A − diag d‖` of a diagonal entry), `cluster_family` (a cluster of equal multipliers with
  `M̂ = 0` and the rest of the modes, uniformly over a compact family).
* The pump without first-order resonance: `pump_Mhat_eq_zero`, `pump_Nhat_two`,
  `pump_Nhat_neg_two` (the harmonic-`±2` entries of `N̂`), `s2_nonres` (the shift `s₂`).
* The network frame: `kreinLeft_dotProduct`, `star_kreinLeft_dotProduct`, `frame_entry`; the
  pair and the rest: `Rest`, `pairEquiv`; couplings: `coupling`, `coupling_eq`, `coupling_comm`;
  `lN` (the modal eigenvalues `±jΩ_k`); `secondShift`, `secondHalfWidth`; the modal data
  `netData`; the second-order slow flow: `netData_Nhat_pair`, `netData_Nhat_rest`,
  `Nhat_eq_zero`.
* The reduction: `network_pair` (the pair matrix `Z₁` near `tongueN(a + s(m), a₂(m), d_mm/2)`, the
  rest matrix `Z₂` near `N̂₂₂`, every multiplier from one of them; uniform over a compact `K`).
* Floquet level: `network_tongue_unstable` (inside the tongue, uniform over `K`),
  `network_tongue_damped` (outside, all `d_kk > 0`: every `|μ| < 1`, uniform over `K`),
  `network_tongue_stable` (outside, undamped: multipliers on the unit circle, bounded powers).

Corrections.
* None for the network: the tongue is at `ω_p = Ω_m + O(ε²)` with width `O(ε²)`, as the source
  states. Its centre is `Ω_m − ε²s(m)` and its half-width `ε²a₂(m)`, both with contributions of
  every mode coupled to `m` by `P`. The asymmetry about `ω_p = Ω_m` already recorded for one mode
  (`SecondTongue.mathieu_second_shift`) persists; whether `ω_p = Ω_m` itself lies in the tongue is
  the condition `|s(m)| < √(a₂(m)² − (d_mm/2)²)` (for `P = L`, the case of the source, the modes
  decouple and it is the one-mode condition).

Family and connection conclusions.
* None: Floquet theory of the paper's network model (foundation); no engineering model family.
-/

noncomputable section
namespace powerlib.ParametricResonance.NetworkSecondTongue

open Complex Matrix Filter Topology Set
open scoped Matrix.Norms.Operator
open BlockAveraging (physJ)
open SecondOrderAveraging (Data)

section Cluster

variable {α β : Type*} {κ Z : Type*} [Fintype κ] [DecidableEq κ] [Fintype Z] [DecidableEq Z]

omit [DecidableEq Z] in
/-- **An eigenvalue lies near the diagonal** (a Gershgorin bound in the sup norm): if
`A u = μ u`, `u ≠ 0`, then `|μ − d_z| ≤ ‖A − diag d‖` for some `z` (the index where `|u_z|` is
largest). -/
@[tmio T, powerlib_foundation] theorem exists_near_diagonal [DecidableEq Z] {A : Matrix Z Z ℂ}
    (d : Z → ℂ) {μ : ℂ} {u : Z → ℂ} (hu : u ≠ 0) (h : A *ᵥ u = μ • u) :
    ∃ z, ‖μ - d z‖ ≤ ‖A - diagonal d‖ := by
  have hne : Nonempty Z := by
    by_contra hZ
    exact hu (funext fun z => (hZ ⟨z⟩).elim)
  obtain ⟨z, -, hz⟩ := Finset.exists_max_image Finset.univ (fun z => ‖u z‖) Finset.univ_nonempty
  have hun : ‖u‖ = ‖u z‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun z' => hz z' (Finset.mem_univ _))
    (norm_le_pi_norm u z)
  have hpos : 0 < ‖u z‖ := hun ▸ norm_pos_iff.2 hu
  refine ⟨z, le_of_mul_le_mul_right ?_ hpos⟩
  have e : (μ - d z) * u z = ((A - diagonal d) *ᵥ u) z := by
    rw [sub_mulVec, h]
    simp [mulVec_diagonal, sub_mul]
  rw [← norm_mul, e, ← hun]
  exact (norm_le_pi_norm _ z).trans (linfty_opNorm_mulVec _ _)

/-- `τ⁻¹(A − I) − N = τ⁻¹(A − q) + (Tε²/2) N²` with `τ = Tε²` and `q = I + T(ε²N) + (T²/2)(ε²N)²`:
the exact error of reading `A ≈ q` as `A = I + τ Z`. -/
@[tmio T, powerlib_foundation] private theorem inv_sub_quad (A N : Matrix κ κ ℂ) {T ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) :
    ((T * ε ^ 2 : ℝ) : ℂ)⁻¹ • (A - 1) - N = ((T * ε ^ 2 : ℝ) : ℂ)⁻¹ • (A - (1 +
      (T : ℂ) • ((ε : ℂ) ^ 2 • N) + ((T : ℂ) ^ 2 / 2) • (((ε : ℂ) ^ 2 • N) * ((ε : ℂ) ^ 2 • N)))) +
      ((T : ℂ) / 2 * (ε : ℂ) ^ 2) • (N * N) := by
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  rw [smul_mul_smul_comm]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- `‖(Tε²/2) M²‖ ≤ (T/2) b² ε` for `‖M‖ ≤ b`, `0 < ε ≤ 1`. -/
@[tmio T, powerlib_foundation] private theorem norm_half_sq (M : Matrix κ κ ℂ) {T ε b : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : ‖M‖ ≤ b) :
    ‖((T : ℂ) / 2 * (ε : ℂ) ^ 2) • (M * M)‖ ≤ T / 2 * b ^ 2 * ε := by
  rw [norm_smul, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hT.le, Real.norm_of_nonneg hε.le, Complex.norm_ofNat]
  have hb : 0 ≤ b := (norm_nonneg _).trans hM
  have h1 : ‖M * M‖ ≤ b ^ 2 := (norm_mul_le _ _).trans (by
    rw [sq]; exact mul_le_mul hM hM (norm_nonneg _) hb)
  have hε2 : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε1 two_ne_zero
  calc T / 2 * ε ^ 2 * ‖M * M‖ ≤ T / 2 * ε * b ^ 2 := by gcongr
    _ = T / 2 * b ^ 2 * ε := by ring

/-- **A cluster of equal multipliers with vanishing first-order slow flow, uniformly over a compact
family, and the rest of the modes.** Let `d` be a modal system on `κ ⊕ Z` (`ω > 0`,
`T = 2π/ω`) whose cluster modes share the multiplier `e^{Tλ_{inl i}} = c`, `|c| = 1`, the rest
`e^{Tλ_{inr z}} ≠ c`, with `M̂ = 0`, and let the second-order coefficients `n_b(p)` depend
continuously on `p` in a compact `S`. There are `C'` and `ε₀ > 0` such that for `p ∈ S`,
`0 < ε ≤ ε₀`, every remainder `‖R‖ ≤ C_R` and every fundamental matrix `X`, two matrices `Z₁`,
`Z₂` within `C'ε` of the blocks `N̂₁₁`, `N̂₂₂` of the second-order slow flow describe the
monodromy: every root `y` of `det(y − Z₁)` gives the multiplier `c(1 + Tε²y)`, and every
multiplier is one of these or an eigenvalue of `E(I + Tε²Z₂)`, `E = diag(e^{Tλ_{inr z}})`. The
separation of the cluster roots is only `O(ε²)` (`Data.cluster_reduce`, with
`Z₁ = (c⁻¹P' − I)/(Tε²)`, `Z₂ = (E⁻¹S' − I)/(Tε²)`). -/
@[tmio T, powerlib_foundation] theorem cluster_family (d : Data (κ ⊕ Z) α β) (hω : 0 < d.ω)
    {c : ℂ} (hc1 : ‖c‖ = 1) (hc : ∀ i, cexp ((2 * Real.pi / d.ω : ℝ) * d.lam (Sum.inl i)) = c)
    (hnr : ∀ z, cexp ((2 * Real.pi / d.ω : ℝ) * d.lam (Sum.inr z)) ≠ c) (hM : d.Mhat = 0)
    {P : Type*} [TopologicalSpace P] {n : P → β → Matrix (κ ⊕ Z) (κ ⊕ Z) ℂ}
    (hn : ∀ b ∈ d.K₂, Continuous fun p => n p b) {S : Set P} (hS : IsCompact S) (CR : ℝ) :
    ∃ C' ε₀ : ℝ, 0 < ε₀ ∧ ∀ p ∈ S, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ R : ℝ → Matrix (κ ⊕ Z) (κ ⊕ Z) ℂ, (∀ t ∈ Icc 0 (2 * Real.pi / d.ω), ‖R t‖ ≤ CR) →
      ∀ X : ℝ → Matrix (κ ⊕ Z) (κ ⊕ Z) ℂ, X 0 = 1 →
      (∀ t, HasDerivAt X ((d.withN (n p)).sys ε R t * X t) t) →
      ∃ (Z₁ : Matrix κ κ ℂ) (Z₂ : Matrix Z Z ℂ),
        ‖Z₁ - (d.withN (n p)).Nhat.toBlocks₁₁‖ ≤ C' * ε ∧
        ‖Z₂ - (d.withN (n p)).Nhat.toBlocks₂₂‖ ≤ C' * ε ∧
        (∀ y : ℂ, (y • (1 : Matrix κ κ ℂ) - Z₁).det = 0 →
          ∃ v : κ ⊕ Z → ℂ, v ≠ 0 ∧ X (2 * Real.pi / d.ω) *ᵥ v =
            (c * (1 + ((2 * Real.pi / d.ω * ε ^ 2 : ℝ) : ℂ) * y)) • v) ∧
        ∀ (μ : ℂ) (v : κ ⊕ Z → ℂ), v ≠ 0 → X (2 * Real.pi / d.ω) *ᵥ v = μ • v →
          (∃ y : ℂ, (y • (1 : Matrix κ κ ℂ) - Z₁).det = 0 ∧
            μ = c * (1 + ((2 * Real.pi / d.ω * ε ^ 2 : ℝ) : ℂ) * y)) ∨
          ∃ u : Z → ℂ, u ≠ 0 ∧ (diagonal (fun z => cexp ((2 * Real.pi / d.ω : ℝ) *
            d.lam (Sum.inr z))) * (1 + ((2 * Real.pi / d.ω * ε ^ 2 : ℝ) : ℂ) • Z₂)) *ᵥ u =
            μ • u := by
  have hl : Continuous fun _ : P => d.lam := continuous_const
  have hm : ∀ a ∈ d.K, Continuous fun _ : P => d.m a := fun _ _ => continuous_const
  have hr : ∀ (k : ℤ) i j (p q : P), ((k * d.ω : ℝ) : ℂ) * I - d.lam i + d.lam j = 0 →
      ((k * d.ω : ℝ) : ℂ) * I - d.lam i + d.lam j = 0 := fun _ _ _ _ _ h => h
  obtain ⟨Km, hKm⟩ := Data.monodromy_family (f := d.f) (f₂ := d.f₂) hω hl hm hn hr hS CR
  simp only [Data.fam_withN] at hKm
  set T := 2 * Real.pi / d.ω with hT
  have hT0 : 0 < T := by positivity
  obtain ⟨BV, hBV⟩ := hS.exists_bound_of_continuousOn
    ((Data.continuous_V (f := d.f) (f₂ := d.f₂) hl hm hn hr).comp
      (continuous_id.prodMk continuous_const)).continuousOn
  obtain ⟨BN, hBN⟩ := hS.exists_bound_of_continuousOn
    (Data.continuous_Nhat (f := d.f) (f₂ := d.f₂) hl hm hn hr).continuousOn
  simp only [Function.comp_apply, Data.fam_withN] at hBV hBN
  set w0 := ‖d.W 0‖ + |BV| + ‖d.W 0‖ * |BV| with hw0
  have hw00 : 0 ≤ w0 := by rw [hw0]; positivity
  obtain ⟨d₀, hd₀, hd₀z⟩ := SecondOrderAveraging.exists_gap_ne hnr
  set E : Matrix Z Z ℂ := diagonal fun z => cexp ((T : ℂ) * d.lam (Sum.inr z)) with hE
  set Ei : Matrix Z Z ℂ := diagonal fun z => (cexp ((T : ℂ) * d.lam (Sum.inr z)))⁻¹ with hEi
  have hEiE : Ei * E = 1 := by
    rw [hE, hEi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext z; exact inv_mul_cancel₀ (Complex.exp_ne_zero _)
  have hEEi : E * Ei = 1 := by
    rw [hE, hEi, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext z; exact mul_inv_cancel₀ (Complex.exp_ne_zero _)
  set K := |Km| with hK
  set b := |BN| with hb
  set q₀ := T * b + T ^ 2 * b ^ 2 / 2 with hq₀
  set G := 2 * K + q₀ * (‖c‖ + ‖E‖) with hG
  have hG0 : 0 ≤ G := by positivity
  refine ⟨4 * K / T * (1 + ‖Ei‖) + T / 2 * b ^ 2, min 1 (min (1 / (2 * w0 + 2)) (d₀ / (6 * G + 1))),
    lt_min one_pos (lt_min (by positivity) (by positivity)),
    fun p hp ε hε0 hεδ R hR X hX0 hX => ?_⟩
  set e := d.withN (n p) with he
  have hε1 : ε ≤ 1 := hεδ.trans (min_le_left _ _)
  have hεw : ε < 1 / (2 * w0 + 1) :=
    (hεδ.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
      (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  have hεd : ε ≤ d₀ / (6 * G + 1) := hεδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hm := hKm p hp ε hε0.le hε1 R hR X hX0 hX
  have hm' : ‖X T * e.nearId ε 0 - e.nearId ε 0 *
      NormedSpace.exp ((2 * Real.pi / e.ω) • diagonal e.lam) * e.flow2 ε (2 * Real.pi / e.ω)‖ ≤
      K * ε ^ 3 := hm.trans (mul_le_mul_of_nonneg_right (le_abs_self Km) (by positivity))
  have hNb : ‖e.Nhat‖ ≤ b := (hBN p hp).trans (le_abs_self _)
  have hWV : ‖e.W 0‖ + ‖e.V 0‖ + ‖e.W 0‖ * ‖e.V 0‖ ≤ w0 := by
    have hV : ‖e.V 0‖ ≤ |BV| := (hBV p hp).trans (le_abs_self _)
    have hWe : e.W 0 = d.W 0 := rfl
    rw [hWe, hw0]
    gcongr
  set N := e.Nhat with hNd
  have hslow : e.slow ε = ((ε : ℂ) ^ 2) • N := by
    rw [Data.slow, show e.Mhat = d.Mhat from rfl, hM, smul_zero, zero_add]
  have hBn : ‖e.slow ε‖ ≤ ε * b := by
    rw [hslow, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    have : ε ^ 2 ≤ ε := pow_le_of_le_one hε0.le hε1 two_ne_zero
    calc ε ^ 2 * ‖N‖ ≤ ε * b := mul_le_mul this hNb (norm_nonneg _) hε0.le
      _ = ε * b := rfl
  have hC := e.nearId_half hε0.le hε1 hWV hεw
  have hεR : 6 * d₀⁻¹ * (ε * (2 * K + (2 * Real.pi / e.ω * b + (2 * Real.pi / e.ω) ^ 2 * b ^ 2 /
      2) * (‖c‖ + ‖diagonal fun z => cexp ((2 * Real.pi / e.ω : ℝ) * e.lam (Sum.inr z))‖))) ≤
      1 := by
    change 6 * d₀⁻¹ * (ε * G) ≤ 1
    rw [le_div_iff₀ (by positivity)] at hεd
    rw [mul_comm 6 d₀⁻¹, mul_assoc, inv_mul_le_iff₀ hd₀]
    nlinarith
  obtain ⟨P', hP', hlift, S', hS', hcases⟩ := e.cluster_reduce hω hc hd₀ hd₀z hε0.le hε1
    (abs_nonneg _) (abs_nonneg _) hBn hC hεR hm'
  change ‖P' - c • (1 + (T : ℂ) • (e.slow ε).toBlocks₁₁ + ((T : ℂ) ^ 2 / 2) •
    ((e.slow ε).toBlocks₁₁ * (e.slow ε).toBlocks₁₁))‖ ≤ 4 * (K * ε ^ 3) at hP'
  change ‖S' - E * (1 + (T : ℂ) • (e.slow ε).toBlocks₂₂ + ((T : ℂ) ^ 2 / 2) •
    ((e.slow ε).toBlocks₂₂ * (e.slow ε).toBlocks₂₂))‖ ≤ 4 * (K * ε ^ 3) at hS'
  have hb1 : (e.slow ε).toBlocks₁₁ = ((ε : ℂ) ^ 2) • N.toBlocks₁₁ := by
    rw [hslow]; rfl
  have hb2 : (e.slow ε).toBlocks₂₂ = ((ε : ℂ) ^ 2) • N.toBlocks₂₂ := by
    rw [hslow]; rfl
  rw [hb1] at hP'
  rw [hb2] at hS'
  have hc0 : c ≠ 0 := fun h => by rw [h, norm_zero] at hc1; exact zero_ne_one hc1
  have hTe : (0 : ℝ) < T * ε ^ 2 := by positivity
  have hTe' : ((T * ε ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hTe.ne'
  set τ : ℂ := ((T * ε ^ 2 : ℝ) : ℂ) with hτ
  set Z₁ := τ⁻¹ • (c⁻¹ • P' - 1) with hZ₁
  set Z₂ := τ⁻¹ • (Ei * S' - 1) with hZ₂
  have hPZ : P' = c • (1 + τ • Z₁) := by
    rw [hZ₁, smul_smul, mul_inv_cancel₀ hTe', one_smul, add_sub_cancel, smul_smul,
      mul_inv_cancel₀ hc0, one_smul]
  have hSZ : S' = E * (1 + τ • Z₂) := by
    rw [hZ₂, smul_smul, mul_inv_cancel₀ hTe', one_smul, add_sub_cancel, ← Matrix.mul_assoc,
      hEEi, Matrix.one_mul]
  have hτn : ‖τ⁻¹‖ = (T * ε ^ 2)⁻¹ := by
    rw [norm_inv, hτ, Complex.norm_real, Real.norm_of_nonneg hTe.le]
  have hlin : (T * ε ^ 2)⁻¹ * (4 * (K * ε ^ 3)) = 4 * K / T * ε := by
    field_simp
  refine ⟨Z₁, Z₂, ?_, ?_, fun y hy => ?_, fun μ v hv hμv => ?_⟩
  · -- `Z₁` is within `C' ε` of `N̂₁₁`
    have e1 := inv_sub_quad (c⁻¹ • P') N.toBlocks₁₁ hT0 hε0
    have e2 : c⁻¹ • P' - (1 + (T : ℂ) • ((ε : ℂ) ^ 2 • N.toBlocks₁₁) + ((T : ℂ) ^ 2 / 2) •
        (((ε : ℂ) ^ 2 • N.toBlocks₁₁) * ((ε : ℂ) ^ 2 • N.toBlocks₁₁))) =
        c⁻¹ • (P' - c • (1 + (T : ℂ) • ((ε : ℂ) ^ 2 • N.toBlocks₁₁) + ((T : ℂ) ^ 2 / 2) •
        (((ε : ℂ) ^ 2 • N.toBlocks₁₁) * ((ε : ℂ) ^ 2 • N.toBlocks₁₁)))) := by
      rw [smul_sub, smul_smul c⁻¹ c, inv_mul_cancel₀ hc0, one_smul]
    rw [← hZ₁, e2] at e1
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hτn, norm_inv, hc1, inv_one, one_mul]
    have h1 := mul_le_mul_of_nonneg_left hP' (inv_nonneg.2 hTe.le)
    rw [hlin] at h1
    have h2 := norm_half_sq N.toBlocks₁₁ hT0 hε0 hε1
      ((BlockAveraging.norm_toBlocks_le N).1.trans hNb)
    have h3 : 0 ≤ 4 * K / T * ‖Ei‖ * ε := by positivity
    have e3 : (4 * K / T * (1 + ‖Ei‖) + T / 2 * b ^ 2) * ε =
        4 * K / T * ε + 4 * K / T * ‖Ei‖ * ε + T / 2 * b ^ 2 * ε := by ring
    rw [e3]
    linarith
  · -- `Z₂` is within `C' ε` of `N̂₂₂`
    have e1 := inv_sub_quad (Ei * S') N.toBlocks₂₂ hT0 hε0
    have e2 : Ei * S' - (1 + (T : ℂ) • ((ε : ℂ) ^ 2 • N.toBlocks₂₂) + ((T : ℂ) ^ 2 / 2) •
        (((ε : ℂ) ^ 2 • N.toBlocks₂₂) * ((ε : ℂ) ^ 2 • N.toBlocks₂₂))) =
        Ei * (S' - E * (1 + (T : ℂ) • ((ε : ℂ) ^ 2 • N.toBlocks₂₂) + ((T : ℂ) ^ 2 / 2) •
        (((ε : ℂ) ^ 2 • N.toBlocks₂₂) * ((ε : ℂ) ^ 2 • N.toBlocks₂₂)))) := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc Ei E, hEiE, Matrix.one_mul]
    rw [← hZ₂, e2] at e1
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hτn]
    have h0 : ‖Ei * (S' - E * (1 + (T : ℂ) • ((ε : ℂ) ^ 2 • N.toBlocks₂₂) + ((T : ℂ) ^ 2 / 2) •
        (((ε : ℂ) ^ 2 • N.toBlocks₂₂) * ((ε : ℂ) ^ 2 • N.toBlocks₂₂))))‖ ≤
        ‖Ei‖ * (4 * (K * ε ^ 3)) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hS' (norm_nonneg _))
    have h1 := mul_le_mul_of_nonneg_left h0 (inv_nonneg.2 hTe.le)
    rw [mul_left_comm, hlin] at h1
    have h2 := norm_half_sq N.toBlocks₂₂ hT0 hε0 hε1
      ((BlockAveraging.norm_toBlocks_le N).2.2.2.trans hNb)
    have h3 : 0 ≤ 4 * K / T * ε := by positivity
    have e3 : (4 * K / T * (1 + ‖Ei‖) + T / 2 * b ^ 2) * ε =
        4 * K / T * ε + ‖Ei‖ * (4 * K / T * ε) + T / 2 * b ^ 2 * ε := by ring
    rw [e3]
    linarith
  · -- a root of `Z₁` gives a multiplier
    obtain ⟨u, hu, hZu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hy
    have hZu' : Z₁ *ᵥ u = y • u := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hZu
      exact hZu.symm
    refine hlift _ u hu ?_
    rw [hPZ, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, hZu', smul_smul]
    module
  · -- every multiplier comes from `Z₁` or from the rest
    rcases hcases μ v hv hμv with ⟨u, hu, hPu⟩ | ⟨u, hu, hSu⟩
    · left
      have hZu : Z₁ *ᵥ u = ((μ / c - 1) / τ) • u := by
        rw [hZ₁, smul_mulVec, sub_mulVec, smul_mulVec, one_mulVec, hPu, smul_smul]
        module
      refine ⟨(μ / c - 1) / τ, Matrix.exists_mulVec_eq_zero_iff.1 ⟨u, hu, ?_⟩, ?_⟩
      · rw [sub_mulVec, smul_mulVec, one_mulVec, hZu, sub_self]
      · field_simp
        ring
    · right
      exact ⟨u, hu, by rw [← hSZ]; exact hSu⟩

end Cluster

section Pump

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*}
open SecondOrderAveraging (pump resSet mem_resSet secular resCoeff genCoeff freq)

/-- Without first-order resonance (`jω − λ_k + λ_l ≠ 0` for all `k`, `l`) and without a constant
first-order term, no harmonic of the first-order term of `pump` keeps anything. -/
@[tmio T, powerlib_foundation] private theorem pump_resCoeff (lam : ι → ℂ) (At Bt : Matrix ι ι ℂ)
    (ω : ℝ) (h1 : ∀ k l, (ω : ℂ) * I - lam k + lam l ≠ 0) (a : Fin 3) :
    resCoeff lam ![0, 1, -1] ![0, (1 / 2 : ℂ) • At, (1 / 2 : ℂ) • Bt] ω a = 0 := by
  ext i j
  simp only [resCoeff, SecondOrderShift.resPart, of_apply, Matrix.zero_apply]
  split_ifs with h
  · rw [mem_resSet, freq] at h
    fin_cases a
    · simp
    · exact absurd (by simpa using h) (h1 i j)
    · exact absurd (by simp at h; linear_combination -h : (ω : ℂ) * I - lam j + lam i = 0) (h1 j i)
  · rfl

/-- Without first-order resonance and without a constant first-order term, the first-order slow
flow of `pump` vanishes: `M̂ = 0`. -/
@[tmio T, powerlib_foundation] theorem pump_Mhat_eq_zero (lam : ι → ℂ) (At Bt : Matrix ι ι ℂ)
    (ω : ℝ) (K₂ : Finset β) (f₂ : β → ℤ) (n : β → Matrix ι ι ℂ)
    (h1 : ∀ k l, (ω : ℂ) * I - lam k + lam l ≠ 0) : (pump lam 0 At Bt ω K₂ f₂ n).Mhat = 0 := by
  rw [Data.Mhat, secular]
  exact Finset.sum_eq_zero fun a _ => pump_resCoeff lam At Bt ω h1 a

/-- **The harmonic-`2` entries of the second-order slow flow.** Without first-order resonance and
without a constant first-order term, an entry `(i, j)` with `λ_i − λ_j = 2jω` of `N̂` is
`Σ_k Ã_ik Ã_kj/(4(jω − λ_k + λ_j)) + Σ_{f₂_b = 2} (n_b)_ij`: the product of the pump with the
generator of its own harmonic (`SecondOrderAveraging.secular_apply`). -/
@[tmio T, powerlib_foundation] theorem pump_Nhat_two (lam : ι → ℂ) (At Bt : Matrix ι ι ℂ)
    {ω : ℝ} (hω : ω ≠ 0) (K₂ : Finset β) (f₂ : β → ℤ) (n : β → Matrix ι ι ℂ)
    (h1 : ∀ k l, (ω : ℂ) * I - lam k + lam l ≠ 0) {i j : ι}
    (hij : lam i - lam j = 2 * ((ω : ℂ) * I)) :
    (pump lam 0 At Bt ω K₂ f₂ n).Nhat i j =
      (∑ k, At i k * At k j / (4 * ((ω : ℂ) * I - lam k + lam j))) +
        ∑ b ∈ K₂, if f₂ b = 2 then n b i j else 0 := by
  have hR := pump_resCoeff lam At Bt ω h1
  rw [Data.Nhat]
  refine (SecondOrderAveraging.secular_apply (lam := lam) (pump lam 0 At Bt ω K₂ f₂ n).idx₂
    (pump lam 0 At Bt ω K₂ f₂ n).f₂' (pump lam 0 At Bt ω K₂ f₂ n).n₂ hω (h₀ := 2)
    (by rw [hij]; push_cast; ring)).trans ?_
  simp only [pump, Data.idx₂, Data.f₂', Data.n₂, Finset.sum_disjSum, Sum.elim_inl,
    Sum.elim_inr, Finset.univ_product_univ, Fintype.sum_prod_type, Fin.sum_univ_three, hR,
    Matrix.mul_zero, sub_zero]
  simp only [cons_val_zero, cons_val_one, cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd,
    tail_cons, head_cons]
  norm_num
  simp only [mul_apply, genCoeff, SecondOrderShift.gen, of_apply, mem_resSet, freq,
    cons_val_zero, cons_val_one]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := h1 k j
  push_cast
  split_ifs with hc
  · exact absurd (by simpa using hc) hk
  simp only [Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The harmonic-`(−2)` entries: for `λ_i − λ_j = −2jω`,
`N̂_ij = Σ_k B̃_ik B̃_kj/(4(−jω − λ_k + λ_j)) + Σ_{f₂_b = −2} (n_b)_ij`. -/
@[tmio T, powerlib_foundation] theorem pump_Nhat_neg_two (lam : ι → ℂ) (At Bt : Matrix ι ι ℂ)
    {ω : ℝ} (hω : ω ≠ 0) (K₂ : Finset β) (f₂ : β → ℤ) (n : β → Matrix ι ι ℂ)
    (h1 : ∀ k l, (ω : ℂ) * I - lam k + lam l ≠ 0) {i j : ι}
    (hij : lam i - lam j = -(2 * ((ω : ℂ) * I))) :
    (pump lam 0 At Bt ω K₂ f₂ n).Nhat i j =
      (∑ k, Bt i k * Bt k j / (4 * (-((ω : ℂ) * I) - lam k + lam j))) +
        ∑ b ∈ K₂, if f₂ b = -2 then n b i j else 0 := by
  have hR := pump_resCoeff lam At Bt ω h1
  rw [Data.Nhat]
  refine (SecondOrderAveraging.secular_apply (lam := lam) (pump lam 0 At Bt ω K₂ f₂ n).idx₂
    (pump lam 0 At Bt ω K₂ f₂ n).f₂' (pump lam 0 At Bt ω K₂ f₂ n).n₂ hω (h₀ := -2)
    (by rw [hij]; push_cast; ring)).trans ?_
  simp only [pump, Data.idx₂, Data.f₂', Data.n₂, Finset.sum_disjSum, Sum.elim_inl,
    Sum.elim_inr, Finset.univ_product_univ, Fintype.sum_prod_type, Fin.sum_univ_three, hR,
    Matrix.mul_zero, sub_zero]
  simp only [cons_val_zero, cons_val_one, cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd,
    tail_cons, head_cons]
  norm_num
  simp only [mul_apply, genCoeff, SecondOrderShift.gen, of_apply, mem_resSet, freq,
    cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, tail_cons, head_cons]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : -((ω : ℂ) * I) - lam k + lam j ≠ 0 := fun h => h1 j k (by linear_combination -h)
  push_cast
  split_ifs with hc
  · exact absurd (by simpa using hc) hk
  simp only [Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The second-order shift `s₂` without first-order resonance: every term is kept,
`s₂(m) = Σ_k Ã_mk B̃_km/(4(λ_m − λ_k − jω)) + B̃_mk Ã_km/(4(λ_m − λ_k + jω))`. -/
@[tmio T, powerlib_foundation] theorem s2_nonres (lam : ι → ℂ) (At Bt : Matrix ι ι ℂ) (ω : ℝ)
    (h1 : ∀ k l, (ω : ℂ) * I - lam k + lam l ≠ 0) (m : ι) :
    SecondOrderShift.s2 lam At Bt ω (resSet lam ((ω : ℂ) * I)) m =
      ∑ k, (At m k * Bt k m / (4 * (lam m - lam k - ω * I)) +
        Bt m k * At k m / (4 * (lam m - lam k + ω * I))) := by
  simp [SecondOrderShift.s2, mem_resSet, h1]

omit [DecidableEq ι] in
/-- The detuning shift of a vanishing constant coupling is zero. -/
@[tmio T, powerlib_foundation] private theorem detuneShift_zero (lam : ι → ℂ)
    (m : ι) : SecondOrderAveraging.detuneShift lam 0 m = 0 := by
  simp [SecondOrderAveraging.detuneShift]

end Pump

section Network

variable {n : Type*} [Fintype n] [DecidableEq n]
open NetworkOscillator (stateMatrix modMatrix modeVec)
open Krein (kreinQ kreinLeft)
open SecondOrderAveraging (pump)
open SecondTongue (tongueN)
open BlockAveraging (expS)
open TwoToOne (modReal)

/-- The Krein row `l_kᴴ = r_kᴴ J/(2jΩ_k)` of the mode `r_k = [v_k; jΩ_k v_k]` (`‖v_k‖ = 1`) read
against `[x; y]`: `l_kᴴ [x; y] = v_kᴴx/2 − (j/(2Ω_k)) v_kᴴy`
(`NetworkOscillator.kreinQ_modeVec`). -/
@[tmio T, powerlib_foundation] theorem kreinLeft_dotProduct {Ω : ℝ} (hΩ : Ω ≠ 0) {v : n → ℂ}
    (hv : star v ⬝ᵥ v = 1) (x y : n → ℂ) :
    kreinLeft (-J n ℂ) (modeVec Ω v) ⬝ᵥ Sum.elim x y =
      (star v ⬝ᵥ x) / 2 - I / (2 * Ω) * (star v ⬝ᵥ y) := by
  rw [kreinLeft, NetworkOscillator.kreinQ_modeVec Ω hv, smul_dotProduct, ← dotProduct_mulVec,
    NetworkOscillator.negJ_eq, fromBlocks_mulVec, modeVec, Function.star_sumElim,
    Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim]
  simp only [Matrix.zero_mulVec, Matrix.one_mulVec, zero_add, add_zero, Matrix.neg_mulVec,
    star_smul, smul_dotProduct, dotProduct_neg, smul_eq_mul, Complex.star_def, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  have hΩ' : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ
  rw [mul_inv, Complex.inv_I]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- The conjugate Krein row `l̄_kᴴ` of a real mode vector (`v̄_k = v_k`) read against `[x; y]`:
`v_kᴴx/2 + (j/(2Ω_k)) v_kᴴy`. -/
@[tmio T, powerlib_foundation] theorem star_kreinLeft_dotProduct {Ω : ℝ} (hΩ : Ω ≠ 0)
    {v : n → ℂ} (hv : star v ⬝ᵥ v = 1) (hvr : star v = v) (x y : n → ℂ) :
    star (kreinLeft (-J n ℂ) (modeVec Ω v)) ⬝ᵥ Sum.elim x y =
      (star v ⬝ᵥ x) / 2 + I / (2 * Ω) * (star v ⬝ᵥ y) := by
  have e : Sum.elim x y = star (Sum.elim (star x) (star y)) := by
    rw [Function.star_sumElim, star_star, star_star]
  rw [e, star_dotProduct_star, dotProduct_comm, kreinLeft_dotProduct hΩ hv]
  simp only [star_sub, star_div₀, star_mul', ← star_dotProduct_star, star_star, hvr]
  simp [Complex.conj_ofReal]
  rw [dotProduct_comm x, dotProduct_comm y]
  ring

/-- The modes of the network other than the pair `m`, `m̄`. -/
abbrev Rest (m : n) := {i : n ⊕ n // i ≠ Sum.inl m ∧ i ≠ Sum.inr m}

/-- The modal indices with the pair `m`, `m̄` first (`Fin 2`) and the other modes after it. -/
def pairEquiv (m : n) : Fin 2 ⊕ Rest m ≃ n ⊕ n where
  toFun := Sum.elim ![Sum.inl m, Sum.inr m] Subtype.val
  invFun i := if h : i = Sum.inl m then Sum.inl 0 else
    if h' : i = Sum.inr m then Sum.inl 1 else Sum.inr ⟨i, h, h'⟩
  left_inv := by
    rintro (i | ⟨i, h1, h2⟩)
    · fin_cases i <;> simp
    · simp [h1, h2]
  right_inv := by
    intro i
    by_cases h : i = Sum.inl m
    · simp [h]
    · by_cases h' : i = Sum.inr m
      · simp [h']
      · simp [h, h']

/-- The coupling `Re(v_lᴴ A v_k)` of two modes through an `n × n` matrix (for real `A` and real
`v_l`, `v_k` the product is real: `coupling_eq`). -/
def coupling (A : Matrix n n ℂ) (v : n → n → ℂ) (l k : n) : ℝ := (star (v l) ⬝ᵥ (A *ᵥ v k)).re

/-- **The centre shift of the second tongue of the mode `m`**:
`s(m) = Σ_l p_ml² (2Ω_m² − Ω_l²)/(4Ω_mΩ_l²(4Ω_m² − Ω_l²))`, `p_ml = v_mᵀ P v_l`; the term `l = m` is
the single-mode shift `p_mm²/(12Ω_m³)`. -/
def secondShift (Ω : n → ℝ) (p : n → n → ℝ) (m : n) : ℝ :=
  ∑ l, p m l ^ 2 * (2 * Ω m ^ 2 - Ω l ^ 2) / (4 * Ω m * Ω l ^ 2 * (4 * Ω m ^ 2 - Ω l ^ 2))

/-- **The half-width of the second tongue of the mode `m`**: `a₂(m) = Σ_l p_ml²/(8Ω_mΩ_l²)`; the
term `l = m` is the single-mode `p_mm²/(8Ω_m³)`. -/
def secondHalfWidth (Ω : n → ℝ) (p : n → n → ℝ) (m : n) : ℝ :=
  ∑ l, p m l ^ 2 / (8 * Ω m * Ω l ^ 2)

omit [DecidableEq n] in
/-- For a real matrix and real vectors, `v_lᴴ A v_k` is real: it equals `coupling A v l k`. -/
@[tmio T, powerlib_foundation] theorem coupling_eq {A : Matrix n n ℂ}
    (hA : A.map (starRingEnd ℂ) = A) {v : n → n → ℂ} (hvr : ∀ k, star (v k) = v k) (l k : n) :
    star (v l) ⬝ᵥ (A *ᵥ v k) = (coupling A v l k : ℂ) := by
  have hl : ∀ i, (starRingEnd ℂ) (v l i) = v l i := fun i => congrFun (hvr l) i
  have hk : ∀ i, (starRingEnd ℂ) (v k i) = v k i := fun i => congrFun (hvr k) i
  have hA' : ∀ i j, (starRingEnd ℂ) (A i j) = A i j := fun i j => congrFun (congrFun hA i) j
  refine (Complex.conj_eq_iff_re.1 ?_).symm
  simp only [dotProduct, mulVec, Pi.star_apply, map_sum, map_mul, Complex.star_def, hl, hk, hA']

omit [DecidableEq n] in
/-- For a symmetric matrix and real vectors the coupling is symmetric. -/
@[tmio T, powerlib_foundation] theorem coupling_comm {A : Matrix n n ℂ} (hAt : Aᵀ = A)
    {v : n → n → ℂ} (hvr : ∀ k, star (v k) = v k) (l k : n) :
    coupling A v l k = coupling A v k l := by
  unfold coupling
  rw [hvr, hvr, dotProduct_mulVec, ← mulVec_transpose, hAt, dotProduct_comm]

/-- **Modal entries of a block matrix in the network frame.** With the columns `r_k`, `r̄_k` and
the rows `l_kᴴ`, `l̄_kᴴ` of `KreinGroups.network_frame` (real orthonormal `v_k`), the entry
`(i, k)` of `Q [[0, 0], [C, D]] P` is `−(s_i j/(2Ω_i)) v_iᴴ (C + jα_k D) v_k`, where `s_i = ±1`
and `α_k = ±Ω_k` on the two copies of `n`. -/
@[tmio T, powerlib_foundation] theorem frame_entry {Ω : n → ℝ} (hΩ : ∀ k, 0 < Ω k)
    {v : n → n → ℂ} (hvv : ∀ k, star (v k) ⬝ᵥ v k = 1) (hvr : ∀ k, star (v k) = v k)
    {P Q : Matrix (n ⊕ n) (n ⊕ n) ℂ}
    (hPl : ∀ k, (fun x => P x (Sum.inl k)) = modeVec (Ω k) (v k))
    (hPr : ∀ k, (fun x => P x (Sum.inr k)) = star (modeVec (Ω k) (v k)))
    (hQl : ∀ k, Q (Sum.inl k) = kreinLeft (-J n ℂ) (modeVec (Ω k) (v k)))
    (hQr : ∀ k, Q (Sum.inr k) = star (kreinLeft (-J n ℂ) (modeVec (Ω k) (v k))))
    (C D : Matrix n n ℂ) (i k : n ⊕ n) :
    (Q * (fromBlocks 0 0 C D : Matrix (n ⊕ n) (n ⊕ n) ℂ) * P) i k =
      -((Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i) * I / (2 * Ω (Sum.elim id id i)) *
        (star (v (Sum.elim id id i)) ⬝ᵥ ((C + (((Sum.elim Ω (fun k => -Ω k) k : ℝ) : ℂ) * I) • D)
          *ᵥ v (Sum.elim id id k)))) := by
  rw [CombinationAveraging.mul_mul_apply_vec]
  have hcol : ∀ k, (fun x => P x k) = Sum.elim (v (Sum.elim id id k))
      ((((Sum.elim Ω (fun k => -Ω k) k : ℝ) : ℂ) * I) • v (Sum.elim id id k)) := by
    rintro (k | k)
    · rw [hPl]; rfl
    · rw [hPr, modeVec, Function.star_sumElim, star_smul, hvr]
      simp [Complex.conj_ofReal]
  rw [hcol, fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rcases i with i | i
  · rw [hQl, kreinLeft_dotProduct (hΩ i).ne' (hvv i)]
    simp only [add_mulVec, smul_mulVec, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Sum.elim_inl, id, dotProduct_zero]
    ring
  · rw [hQr, star_kreinLeft_dotProduct (hΩ i).ne' (hvv i) (hvr i)]
    simp only [add_mulVec, smul_mulVec, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Sum.elim_inr, id, dotProduct_zero]
    ring

/-- `(aj)(bj)/(4cj) = (ab/(4c)) j` for real `a`, `b`, `c`. -/
@[tmio T, powerlib_foundation] private theorem mul_I_div (a b c : ℝ) :
    ((a : ℂ) * I) * ((b : ℂ) * I) / (4 * ((c : ℂ) * I)) = ((a * b / (4 * c) : ℝ) : ℂ) * I := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  push_cast
  field_simp

/-- The pump entries in the network frame: `(s_x/(2Ω_x)) p_{x y} j`. -/
private def gN (Ω : n → ℝ) (p : n → n → ℝ) (x y : n ⊕ n) : ℂ :=
  ((Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) x / (2 * Ω (Sum.elim id id x)) *
    p (Sum.elim id id x) (Sum.elim id id y) : ℝ) : ℂ) * I

/-- The modal eigenvalues `±jΩ_k`. -/
def lN (Ω : n → ℝ) (x : n ⊕ n) : ℂ :=
  ((Sum.elim Ω (fun k => -Ω k) x : ℝ) : ℂ) * I

omit [DecidableEq n] in
/-- The shift `s₂` of `jΩ_m` in the network frame: `−j s(m)` (`secondShift`). -/
@[tmio T, powerlib_foundation] private theorem sum_s2_inl {Ω : n → ℝ}
    (hΩ : ∀ k, 0 < Ω k) {p : n → n → ℝ} (hp : ∀ l k, p l k = p k l) {m : n}
    (h2 : ∀ l, Ω l ≠ 2 * Ω m) :
    ∑ x, (gN Ω p (Sum.inl m) x * gN Ω p x (Sum.inl m) /
        (4 * (lN Ω (Sum.inl m) - lN Ω x - (Ω m : ℂ) * I)) +
      gN Ω p (Sum.inl m) x * gN Ω p x (Sum.inl m) /
        (4 * (lN Ω (Sum.inl m) - lN Ω x + (Ω m : ℂ) * I))) = -I * secondShift Ω p m := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, secondShift, Complex.ofReal_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hl := hΩ l
  have hm := hΩ m
  have h4 : 4 * Ω m ^ 2 - Ω l ^ 2 ≠ 0 := by
    have : 2 * Ω m - Ω l ≠ 0 := fun h => h2 l (by linarith)
    have : 4 * Ω m ^ 2 - Ω l ^ 2 = (2 * Ω m - Ω l) * (2 * Ω m + Ω l) := by ring
    rw [this]; exact mul_ne_zero ‹_› (by linarith)
  have h5 : 2 * Ω m - Ω l ≠ 0 := fun h => h2 l (by linarith)
  simp only [gN, lN, Sum.elim_inl, Sum.elim_inr, id]
  rw [show ((Ω m : ℝ) : ℂ) * I - (Ω l : ℂ) * I - (Ω m : ℂ) * I = ((-Ω l : ℝ) : ℂ) * I by
      push_cast; ring,
    show ((Ω m : ℝ) : ℂ) * I - (Ω l : ℂ) * I + (Ω m : ℂ) * I = ((2 * Ω m - Ω l : ℝ) : ℂ) * I by
      push_cast; ring,
    show ((Ω m : ℝ) : ℂ) * I - ((-Ω l : ℝ) : ℂ) * I - (Ω m : ℂ) * I = ((Ω l : ℝ) : ℂ) * I by
      push_cast; ring,
    show ((Ω m : ℝ) : ℂ) * I - ((-Ω l : ℝ) : ℂ) * I + (Ω m : ℂ) * I =
      ((2 * Ω m + Ω l : ℝ) : ℂ) * I by push_cast; ring]
  simp only [mul_I_div]
  rw [hp l m]
  push_cast
  have hl' : (Ω l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hm' : (Ω m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h4' : (4 * (Ω m : ℂ) ^ 2 - (Ω l : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h4
  have h5' : (2 * (Ω m : ℂ) - (Ω l : ℂ)) ≠ 0 := by exact_mod_cast h5
  have h6' : (2 * (Ω m : ℂ) + (Ω l : ℂ)) ≠ 0 := by
    have : 0 < 2 * Ω m + Ω l := by linarith
    exact_mod_cast this.ne'
  rw [show (4 * (Ω m : ℂ) ^ 2 - (Ω l : ℂ) ^ 2) = (2 * Ω m - Ω l) * (2 * Ω m + Ω l) by ring]
  field_simp
  ring

omit [DecidableEq n] in
/-- The shift `s₂` of `−jΩ_m` in the network frame: `j s(m)`. -/
@[tmio T, powerlib_foundation] private theorem sum_s2_inr
    {Ω : n → ℝ} (hΩ : ∀ k, 0 < Ω k) {p : n → n → ℝ}
    (hp : ∀ l k, p l k = p k l) {m : n} (h2 : ∀ l, Ω l ≠ 2 * Ω m) :
    ∑ x, (gN Ω p (Sum.inr m) x * gN Ω p x (Sum.inr m) /
        (4 * (lN Ω (Sum.inr m) - lN Ω x - (Ω m : ℂ) * I)) +
      gN Ω p (Sum.inr m) x * gN Ω p x (Sum.inr m) /
        (4 * (lN Ω (Sum.inr m) - lN Ω x + (Ω m : ℂ) * I))) = I * secondShift Ω p m := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, secondShift, Complex.ofReal_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hl := hΩ l
  have hm := hΩ m
  have h5 : 2 * Ω m - Ω l ≠ 0 := fun h => h2 l (by linarith)
  simp only [gN, lN, Sum.elim_inl, Sum.elim_inr, id]
  rw [show ((-Ω m : ℝ) : ℂ) * I - (Ω l : ℂ) * I - (Ω m : ℂ) * I =
      ((-(2 * Ω m + Ω l) : ℝ) : ℂ) * I by push_cast; ring,
    show ((-Ω m : ℝ) : ℂ) * I - (Ω l : ℂ) * I + (Ω m : ℂ) * I = ((-Ω l : ℝ) : ℂ) * I by
      push_cast; ring,
    show ((-Ω m : ℝ) : ℂ) * I - ((-Ω l : ℝ) : ℂ) * I - (Ω m : ℂ) * I =
      ((Ω l - 2 * Ω m : ℝ) : ℂ) * I by push_cast; ring,
    show ((-Ω m : ℝ) : ℂ) * I - ((-Ω l : ℝ) : ℂ) * I + (Ω m : ℂ) * I = ((Ω l : ℝ) : ℂ) * I by
      push_cast; ring]
  simp only [mul_I_div]
  rw [hp l m]
  push_cast
  have hl' : (Ω l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hm' : (Ω m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h5' : (2 * (Ω m : ℂ) - (Ω l : ℂ)) ≠ 0 := by exact_mod_cast h5
  have h5'' : ((Ω l : ℂ) - 2 * (Ω m : ℂ)) ≠ 0 := by
    intro h; exact h5' (by linear_combination -h)
  have h6' : (2 * (Ω m : ℂ) + (Ω l : ℂ)) ≠ 0 := by
    have : 0 < 2 * Ω m + Ω l := by linarith
    exact_mod_cast this.ne'
  rw [show (4 * (Ω m : ℂ) ^ 2 - (Ω l : ℂ) ^ 2) = (2 * Ω m - Ω l) * (2 * Ω m + Ω l) by ring]
  field_simp
  ring

omit [DecidableEq n] in
/-- The harmonic-`2` product on the pair `jΩ_m`, `−jΩ_m`: `−j a₂(m)` (`secondHalfWidth`). -/
@[tmio T, powerlib_foundation] private theorem sum_two
    {Ω : n → ℝ} (hΩ : ∀ k, 0 < Ω k) {p : n → n → ℝ}
    (hp : ∀ l k, p l k = p k l) (m : n) :
    ∑ x, gN Ω p (Sum.inl m) x * gN Ω p x (Sum.inr m) /
        (4 * ((Ω m : ℂ) * I - lN Ω x + lN Ω (Sum.inr m))) = -I * secondHalfWidth Ω p m := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, secondHalfWidth, Complex.ofReal_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hl := hΩ l
  have hm := hΩ m
  simp only [gN, lN, Sum.elim_inl, Sum.elim_inr, id]
  rw [show (Ω m : ℂ) * I - ((Ω l : ℝ) : ℂ) * I + ((-Ω m : ℝ) : ℂ) * I = ((-Ω l : ℝ) : ℂ) * I by
      push_cast; ring,
    show (Ω m : ℂ) * I - ((-Ω l : ℝ) : ℂ) * I + ((-Ω m : ℝ) : ℂ) * I = ((Ω l : ℝ) : ℂ) * I by
      push_cast; ring]
  simp only [mul_I_div]
  rw [hp l m]
  push_cast
  have hl' : (Ω l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hm' : (Ω m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  ring

omit [DecidableEq n] in
/-- The harmonic-`(−2)` product on the pair: `j a₂(m)`. -/
@[tmio T, powerlib_foundation] private theorem sum_neg_two
    {Ω : n → ℝ} (hΩ : ∀ k, 0 < Ω k) {p : n → n → ℝ}
    (hp : ∀ l k, p l k = p k l) (m : n) :
    ∑ x, gN Ω p (Sum.inr m) x * gN Ω p x (Sum.inl m) /
        (4 * (-((Ω m : ℂ) * I) - lN Ω x + lN Ω (Sum.inl m))) = I * secondHalfWidth Ω p m := by
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, secondHalfWidth, Complex.ofReal_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hl := hΩ l
  have hm := hΩ m
  simp only [gN, lN, Sum.elim_inl, Sum.elim_inr, id]
  rw [show -((Ω m : ℂ) * I) - ((Ω l : ℝ) : ℂ) * I + ((Ω m : ℝ) : ℂ) * I = ((-Ω l : ℝ) : ℂ) * I by
      push_cast; ring,
    show -((Ω m : ℂ) * I) - ((-Ω l : ℝ) : ℂ) * I + ((Ω m : ℝ) : ℂ) * I = ((Ω l : ℝ) : ℂ) * I by
      push_cast; ring]
  simp only [mul_I_div]
  rw [hp l m]
  push_cast
  have hl' : (Ω l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hm' : (Ω m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  ring

omit [DecidableEq n] in
/-- Every term of `s₂` in the network frame is purely imaginary. -/
@[tmio T, powerlib_foundation] private theorem re_s2_eq_zero
    (Ω : n → ℝ) (p : n → n → ℝ) (ω : ℝ) (i : n ⊕ n) :
    (∑ x, (gN Ω p i x * gN Ω p x i / (4 * (lN Ω i - lN Ω x - (ω : ℂ) * I)) +
      gN Ω p i x * gN Ω p x i / (4 * (lN Ω i - lN Ω x + (ω : ℂ) * I)))).re = 0 := by
  rw [Complex.re_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [gN, lN]
  rw [show ((Sum.elim Ω (fun k => -Ω k) i : ℝ) : ℂ) * I - ((Sum.elim Ω (fun k => -Ω k) x : ℝ) :
      ℂ) * I - (ω : ℂ) * I = ((Sum.elim Ω (fun k => -Ω k) i - Sum.elim Ω (fun k => -Ω k) x - ω :
      ℝ) : ℂ) * I by push_cast; ring,
    show ((Sum.elim Ω (fun k => -Ω k) i : ℝ) : ℂ) * I - ((Sum.elim Ω (fun k => -Ω k) x : ℝ) :
      ℂ) * I + (ω : ℂ) * I = ((Sum.elim Ω (fun k => -Ω k) i - Sum.elim Ω (fun k => -Ω k) x + ω :
      ℝ) : ℂ) * I by push_cast; ring]
  simp only [mul_I_div, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]


/-- The modal data of the network pumped near `Ω_m`. -/
noncomputable def netData (L : Matrix n n ℝ) (Pm : Matrix n n ℂ) (Dh : Matrix n n ℝ) (Ω : n → ℝ)
    (P Q : Matrix (n ⊕ n) (n ⊕ n) ℂ) (m : n) (a : ℝ) : Data (Fin 2 ⊕ Rest m) (Fin 3) Unit :=
  SecondOrderAveraging.modalPump (Q.submatrix (pairEquiv m) id) (P.submatrix id (pairEquiv m))
    (fun x => lN Ω (pairEquiv m x)) 0 (modMatrix Pm) (Ω m) Finset.univ (fun _ => 0)
    (fun _ => (fromBlocks 0 0 0 (-Dh) - (a / Ω m) • stateMatrix L 0).map (algebraMap ℝ ℂ))

/-- The pump matrix of the network: `modMatrix P = [[0, 0], [−P, 0]]`. -/
@[tmio T, powerlib_foundation]
private theorem modMatrix_eq (Pm : Matrix n n ℂ) : modMatrix Pm = fromBlocks 0 0 (-Pm) 0 := by
  rw [modMatrix, NetworkOscillator.negJ_eq, fromBlocks_multiply]
  simp

/-- `netData` is the pump data with the pump `gN` in the network frame, reindexed by
`pairEquiv`. -/
@[tmio T, powerlib_foundation]
private theorem netData_eq {L : Matrix n n ℝ} {Pm : Matrix n n ℂ}
    (hPr : Pm.map (starRingEnd ℂ) = Pm)
    (Dh : Matrix n n ℝ) {Ω : n → ℝ} (hΩ : ∀ k, 0 < Ω k) {v : n → n → ℂ}
    (hvv : ∀ k, star (v k) ⬝ᵥ v k = 1) (hvr : ∀ k, star (v k) = v k)
    {P Q : Matrix (n ⊕ n) (n ⊕ n) ℂ}
    (hPl : ∀ k, (fun x => P x (Sum.inl k)) = modeVec (Ω k) (v k))
    (hPr' : ∀ k, (fun x => P x (Sum.inr k)) = star (modeVec (Ω k) (v k)))
    (hQl : ∀ k, Q (Sum.inl k) = kreinLeft (-J n ℂ) (modeVec (Ω k) (v k)))
    (hQr : ∀ k, Q (Sum.inr k) = star (kreinLeft (-J n ℂ) (modeVec (Ω k) (v k))))
    (m : n) (a : ℝ) :
    netData L Pm Dh Ω P Q m a = pump (fun x => lN Ω (pairEquiv m x)) 0
      ((of (gN Ω (coupling Pm v))).submatrix (pairEquiv m) (pairEquiv m))
      ((of (gN Ω (coupling Pm v))).submatrix (pairEquiv m) (pairEquiv m)) (Ω m) Finset.univ
      (fun _ => 0) (fun _ => Q.submatrix (pairEquiv m) id * (fromBlocks 0 0 0 (-Dh) -
        (a / Ω m) • stateMatrix L 0).map (algebraMap ℝ ℂ) * P.submatrix id (pairEquiv m)) := by
  have hG : Q.submatrix (pairEquiv m) id * modMatrix Pm * P.submatrix id (pairEquiv m) =
      (of (gN Ω (coupling Pm v))).submatrix (pairEquiv m) (pairEquiv m) := by
    ext x y
    have h := frame_entry hΩ hvv hvr hPl hPr' hQl hQr (-Pm) 0 (pairEquiv m x) (pairEquiv m y)
    rw [← modMatrix_eq] at h
    simp only [Matrix.mul_apply, submatrix_apply, id] at h ⊢
    rw [h]
    rcases pairEquiv m x with i | i <;> rcases pairEquiv m y with k | k <;>
      simp [gN, coupling_eq hPr hvr, neg_mulVec] <;> ring
  have hc : (modMatrix Pm).map (starRingEnd ℂ) = modMatrix Pm := by
    rw [modMatrix_eq, fromBlocks_map, Matrix.map_neg _ (map_neg _), hPr]
    simp
  simp only [netData, SecondOrderAveraging.modalPump, hc, hG, Matrix.map_zero _ (map_zero _),
    Matrix.mul_zero, Matrix.zero_mul]

omit [Fintype n] [DecidableEq n] in
/-- Without primary resonance `Ω_k ± Ω_l ≠ Ω_m`, the first-order denominators
`jΩ_m − λ_x + λ_y` of the network frame do not vanish. -/
@[tmio T, powerlib_foundation] private theorem net_h1 {Ω : n → ℝ} (hΩ : ∀ k, 0 < Ω k) {m : n}
    (hN1 : ∀ k l, Ω k + Ω l ≠ Ω m ∧ Ω k - Ω l ≠ Ω m) (x y : n ⊕ n) :
    (Ω m : ℂ) * I - lN Ω x + lN Ω y ≠ 0 := by
  have e : ∀ r : ℝ, (Ω m : ℂ) * I - lN Ω x + lN Ω y = ((r : ℝ) : ℂ) * I →
      r ≠ 0 → (Ω m : ℂ) * I - lN Ω x + lN Ω y ≠ 0 := fun r h hr => by
    rw [h]; exact mul_ne_zero (by exact_mod_cast hr) I_ne_zero
  rcases x with k | k <;> rcases y with l | l
  · refine e (Ω m - Ω k + Ω l) (by simp [lN]; ring) fun h => (hN1 k l).2 (by linarith)
  · refine e (Ω m - Ω k - Ω l) (by simp [lN]; ring) fun h => (hN1 k l).1 (by linarith)
  · refine e (Ω m + Ω k + Ω l) (by simp [lN]; ring) fun h => by linarith [hΩ m, hΩ k, hΩ l]
  · refine e (Ω m + Ω k - Ω l) (by simp [lN]; ring) fun h => (hN1 l k).2 (by linarith)

/-- The diagonal of the constant part `Q[[0, 0], [0, −D]]P − (a/Ω_m)QA₀P` of the network data:
`−D_kk/2` plus the detuning term `−(a/Ω_m) λ_x`. -/
@[tmio T, powerlib_foundation]
private theorem netConst_apply {L : Matrix n n ℝ} (Dh : Matrix n n ℝ) {Ω : n → ℝ}
    (hΩ : ∀ k, 0 < Ω k) {v : n → n → ℂ}
    (hvv : ∀ k, star (v k) ⬝ᵥ v k = 1) (hvr : ∀ k, star (v k) = v k)
    {P Q : Matrix (n ⊕ n) (n ⊕ n) ℂ}
    (hA : Q * (stateMatrix L 0).map (algebraMap ℝ ℂ) * P =
      diagonal (fun i => ((Sum.elim Ω (fun k => -Ω k) i : ℝ) : ℂ) * I))
    (hPl : ∀ k, (fun x => P x (Sum.inl k)) = modeVec (Ω k) (v k))
    (hPr' : ∀ k, (fun x => P x (Sum.inr k)) = star (modeVec (Ω k) (v k)))
    (hQl : ∀ k, Q (Sum.inl k) = kreinLeft (-J n ℂ) (modeVec (Ω k) (v k)))
    (hQr : ∀ k, Q (Sum.inr k) = star (kreinLeft (-J n ℂ) (modeVec (Ω k) (v k))))
    (m : n) (a : ℝ) (x : Fin 2 ⊕ Rest m) :
    (Q.submatrix (pairEquiv m) id * (fromBlocks 0 0 0 (-Dh) -
        (a / Ω m) • stateMatrix L 0).map (algebraMap ℝ ℂ) * P.submatrix id (pairEquiv m)) x x =
      -((coupling (Dh.map (algebraMap ℝ ℂ)) v (Sum.elim id id (pairEquiv m x))
        (Sum.elim id id (pairEquiv m x)) : ℂ) / 2) -
        ((a / Ω m : ℝ) : ℂ) * lN Ω (pairEquiv m x) := by
  have hDr : (Dh.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) = Dh.map (algebraMap ℝ ℂ) := by
    ext i j; simp
  have h1 : (fromBlocks 0 0 0 (-Dh) - (a / Ω m) • stateMatrix L 0).map (algebraMap ℝ ℂ) =
      fromBlocks 0 0 0 (-(Dh.map (algebraMap ℝ ℂ))) -
        ((a / Ω m : ℝ) : ℂ) • (stateMatrix L 0).map (algebraMap ℝ ℂ) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
  have h2 : ∀ M : Matrix (n ⊕ n) (n ⊕ n) ℂ,
      (Q.submatrix (pairEquiv m) id * M * P.submatrix id (pairEquiv m)) x x =
        (Q * M * P) (pairEquiv m x) (pairEquiv m x) := fun M => by
    simp only [Matrix.mul_apply, submatrix_apply, id]
  rw [h2, h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply,
    Matrix.smul_apply, hA, diagonal_apply_eq, frame_entry hΩ hvv hvr hPl hPr' hQl hQr]
  have hc : ∀ k, star (v k) ⬝ᵥ (Dh.map Complex.ofReal *ᵥ v k) =
      (coupling (Dh.map (algebraMap ℝ ℂ)) v k k : ℂ) := fun k => coupling_eq hDr hvr k k
  rcases pairEquiv m x with k | k <;>
  · have hk : (Ω k : ℂ) ≠ 0 := by exact_mod_cast (hΩ k).ne'
    simp [neg_mulVec, smul_mulVec, dotProduct_smul, hc, lN]
    field_simp
    ring_nf
    simp [I_sq]

/-- The `s₂` sum of the reindexed pump is the sum over the network frame. -/
@[tmio T, powerlib_foundation]
private theorem s2_reindex (Ω : n → ℝ) (p : n → n → ℝ) (m : n) (ω : ℝ) (i : Fin 2 ⊕ Rest m) :
    ∑ k, ((of (gN Ω p)).submatrix (pairEquiv m) (pairEquiv m) i k *
        (of (gN Ω p)).submatrix (pairEquiv m) (pairEquiv m) k i /
        (4 * (lN Ω (pairEquiv m i) - lN Ω (pairEquiv m k) - ω * I)) +
      (of (gN Ω p)).submatrix (pairEquiv m) (pairEquiv m) i k *
        (of (gN Ω p)).submatrix (pairEquiv m) (pairEquiv m) k i /
        (4 * (lN Ω (pairEquiv m i) - lN Ω (pairEquiv m k) + ω * I))) =
    ∑ x, (gN Ω p (pairEquiv m i) x * gN Ω p x (pairEquiv m i) /
        (4 * (lN Ω (pairEquiv m i) - lN Ω x - ω * I)) +
      gN Ω p (pairEquiv m i) x * gN Ω p x (pairEquiv m i) /
        (4 * (lN Ω (pairEquiv m i) - lN Ω x + ω * I))) :=
  Equiv.sum_comp (pairEquiv m) (fun x => gN Ω p (pairEquiv m i) x * gN Ω p x (pairEquiv m i) /
        (4 * (lN Ω (pairEquiv m i) - lN Ω x - ω * I)) +
      gN Ω p (pairEquiv m i) x * gN Ω p x (pairEquiv m i) /
        (4 * (lN Ω (pairEquiv m i) - lN Ω x + ω * I)))

/-- **The pair block of the second-order slow flow of the network** is the second-tongue
matrix `tongueN(a + s(m), a₂(m), d_mm/2)`. -/
@[tmio T, powerlib_foundation]
theorem netData_Nhat_pair {L : Matrix n n ℝ} {Pm : Matrix n n ℂ} (hP : Pmᵀ = Pm)
    (hPr : Pm.map (starRingEnd ℂ) = Pm) (Dh : Matrix n n ℝ) {Ω : n → ℝ} (hΩ : ∀ k, 0 < Ω k)
    {v : n → n → ℂ} (hvv : ∀ k, star (v k) ⬝ᵥ v k = 1) (hvr : ∀ k, star (v k) = v k)
    {P Q : Matrix (n ⊕ n) (n ⊕ n) ℂ}
    (hA : Q * (stateMatrix L 0).map (algebraMap ℝ ℂ) * P =
      diagonal (fun i => ((Sum.elim Ω (fun k => -Ω k) i : ℝ) : ℂ) * I))
    (hPl : ∀ k, (fun x => P x (Sum.inl k)) = modeVec (Ω k) (v k))
    (hPr' : ∀ k, (fun x => P x (Sum.inr k)) = star (modeVec (Ω k) (v k)))
    (hQl : ∀ k, Q (Sum.inl k) = kreinLeft (-J n ℂ) (modeVec (Ω k) (v k)))
    (hQr : ∀ k, Q (Sum.inr k) = star (kreinLeft (-J n ℂ) (modeVec (Ω k) (v k))))
    {m : n} (hN1 : ∀ k l, Ω k + Ω l ≠ Ω m ∧ Ω k - Ω l ≠ Ω m) (a : ℝ) :
    (netData L Pm Dh Ω P Q m a).Nhat.toBlocks₁₁ =
      tongueN (a + secondShift Ω (coupling Pm v) m) (secondHalfWidth Ω (coupling Pm v) m)
        (coupling (Dh.map (algebraMap ℝ ℂ)) v m m / 2) := by
  have hω : Ω m ≠ 0 := (hΩ m).ne'
  have hωc : (Ω m : ℂ) ≠ 0 := by exact_mod_cast hω
  have hp : ∀ l k, coupling Pm v l k = coupling Pm v k l := coupling_comm hP hvr
  have h1 : ∀ k l : Fin 2 ⊕ Rest m, (Ω m : ℂ) * I - lN Ω (pairEquiv m k) +
      lN Ω (pairEquiv m l) ≠ 0 := fun k l => net_h1 hΩ hN1 _ _
  have h2 : ∀ l, Ω l ≠ 2 * Ω m := fun l h => (hN1 l m).2 (by linarith)
  have hC := netConst_apply Dh hΩ hvv hvr hA hPl hPr' hQl hQr m a
  rw [netData_eq hPr Dh hΩ hvv hvr hPl hPr' hQl hQr]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [toBlocks₁₁, of_apply, Fin.zero_eta]
    rw [SecondOrderAveraging.pump_Nhat_diag _ _ _ _ hω, s2_nonres _ _ _ _ h1, s2_reindex,
      detuneShift_zero, hC]
    have e0 : pairEquiv m (Sum.inl 0) = Sum.inl m := rfl
    rw [e0, sum_s2_inl hΩ hp h2]
    simp [tongueN, lN]
    field_simp
    ring
  · simp only [toBlocks₁₁, of_apply, Fin.zero_eta, Fin.mk_one]
    rw [pump_Nhat_two _ _ _ hω _ _ _ h1 (by simp [pairEquiv, lN]; ring)]
    have e := Equiv.sum_comp (pairEquiv m) (fun x => gN Ω (coupling Pm v) (Sum.inl m) x *
      gN Ω (coupling Pm v) x (Sum.inr m) / (4 * ((Ω m : ℂ) * I - lN Ω x + lN Ω (Sum.inr m))))
    simp only [submatrix_apply, of_apply] at e ⊢
    rw [show pairEquiv m (Sum.inl 0) = Sum.inl m from rfl,
      show pairEquiv m (Sum.inl 1) = Sum.inr m from rfl, e, sum_two hΩ hp]
    simp [tongueN]
  · simp only [toBlocks₁₁, of_apply, Fin.zero_eta, Fin.mk_one]
    rw [pump_Nhat_neg_two _ _ _ hω _ _ _ h1 (by simp [pairEquiv, lN]; ring)]
    have e := Equiv.sum_comp (pairEquiv m) (fun x => gN Ω (coupling Pm v) (Sum.inr m) x *
      gN Ω (coupling Pm v) x (Sum.inl m) / (4 * (-((Ω m : ℂ) * I) - lN Ω x + lN Ω (Sum.inl m))))
    simp only [submatrix_apply, of_apply] at e ⊢
    rw [show pairEquiv m (Sum.inl 0) = Sum.inl m from rfl,
      show pairEquiv m (Sum.inl 1) = Sum.inr m from rfl, e, sum_neg_two hΩ hp]
    simp [tongueN]
  · simp only [toBlocks₁₁, of_apply, Fin.mk_one]
    rw [SecondOrderAveraging.pump_Nhat_diag _ _ _ _ hω, s2_nonres _ _ _ _ h1, s2_reindex,
      detuneShift_zero, hC]
    have e1 : pairEquiv m (Sum.inl 1) = Sum.inr m := rfl
    rw [e1, sum_s2_inr hΩ hp h2]
    simp [tongueN, lN]
    field_simp
    ring

/-- **The other modes of the network:** the real part of the diagonal of the second-order slow
flow at a mode `z ≠ m, m̄` is `−d_zz/2`. -/
@[tmio T, powerlib_foundation] theorem netData_Nhat_rest {L : Matrix n n ℝ} {Pm : Matrix n n ℂ}
    (hPr : Pm.map (starRingEnd ℂ) = Pm) (Dh : Matrix n n ℝ) {Ω : n → ℝ} (hΩ : ∀ k, 0 < Ω k)
    {v : n → n → ℂ} (hvv : ∀ k, star (v k) ⬝ᵥ v k = 1) (hvr : ∀ k, star (v k) = v k)
    {P Q : Matrix (n ⊕ n) (n ⊕ n) ℂ}
    (hA : Q * (stateMatrix L 0).map (algebraMap ℝ ℂ) * P =
      diagonal (fun i => ((Sum.elim Ω (fun k => -Ω k) i : ℝ) : ℂ) * I))
    (hPl : ∀ k, (fun x => P x (Sum.inl k)) = modeVec (Ω k) (v k))
    (hPr' : ∀ k, (fun x => P x (Sum.inr k)) = star (modeVec (Ω k) (v k)))
    (hQl : ∀ k, Q (Sum.inl k) = kreinLeft (-J n ℂ) (modeVec (Ω k) (v k)))
    (hQr : ∀ k, Q (Sum.inr k) = star (kreinLeft (-J n ℂ) (modeVec (Ω k) (v k))))
    {m : n} (hN1 : ∀ k l, Ω k + Ω l ≠ Ω m ∧ Ω k - Ω l ≠ Ω m) (a : ℝ) (z : Rest m) :
    ((netData L Pm Dh Ω P Q m a).Nhat (Sum.inr z) (Sum.inr z)).re =
      -(coupling (Dh.map (algebraMap ℝ ℂ)) v (Sum.elim id id z.1) (Sum.elim id id z.1) / 2) := by
  have hω : Ω m ≠ 0 := (hΩ m).ne'
  have h1 : ∀ k l : Fin 2 ⊕ Rest m, (Ω m : ℂ) * I - lN Ω (pairEquiv m k) +
      lN Ω (pairEquiv m l) ≠ 0 := fun k l => net_h1 hΩ hN1 _ _
  rw [netData_eq hPr Dh hΩ hvv hvr hPl hPr' hQl hQr, SecondOrderAveraging.pump_Nhat_diag _ _ _ _ hω,
    s2_nonres _ _ _ _ h1, s2_reindex, detuneShift_zero,
    netConst_apply Dh hΩ hvv hvr hA hPl hPr' hQl hQr m a]
  have e : pairEquiv m (Sum.inr z) = z.1 := rfl
  rw [e, Complex.add_re, Complex.add_re, re_s2_eq_zero, zero_add]
  simp [lN]

/-- The second-order slow flow vanishes between two modes with different multipliers. -/
@[tmio T, powerlib_foundation]
theorem Nhat_eq_zero {ι α β : Type*} [Fintype ι] [DecidableEq ι] (d : Data ι α β) (hω : d.ω ≠ 0)
    {i j : ι} (h : cexp ((2 * Real.pi / d.ω : ℝ) * d.lam i) ≠
      cexp ((2 * Real.pi / d.ω : ℝ) * d.lam j)) : d.Nhat i j = 0 :=
  SecondOrderAveraging.secular_apply_eq_zero _ _ _ hω h

/-- `netData` at detuning `a` is `netData` at detuning `0` with its constant term replaced. -/
@[tmio T, powerlib_foundation]
private theorem netData_withN (L : Matrix n n ℝ) (Pm : Matrix n n ℂ) (Dh : Matrix n n ℝ) (Ω : n → ℝ)
    (P Q : Matrix (n ⊕ n) (n ⊕ n) ℂ) (m : n) (a : ℝ) :
    netData L Pm Dh Ω P Q m a = (netData L Pm Dh Ω P Q m 0).withN (fun _ =>
      Q.submatrix (pairEquiv m) id * (fromBlocks 0 0 0 (-Dh) -
        (a / Ω m) • stateMatrix L 0).map (algebraMap ℝ ℂ) * P.submatrix id (pairEquiv m)) := rfl

/-- The reindexed frame. -/
@[tmio T, powerlib_foundation]
private theorem frame_reindex {L : Matrix n n ℝ} {Ω : n → ℝ} {P Q : Matrix (n ⊕ n) (n ⊕ n) ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hA : Q * (stateMatrix L 0).map (algebraMap ℝ ℂ) * P =
      diagonal (fun i => ((Sum.elim Ω (fun k => -Ω k) i : ℝ) : ℂ) * I)) (m : n) :
    Q.submatrix (pairEquiv m) id * P.submatrix id (pairEquiv m) = 1 ∧
      P.submatrix id (pairEquiv m) * Q.submatrix (pairEquiv m) id = 1 ∧
      Q.submatrix (pairEquiv m) id * (stateMatrix L 0).map (algebraMap ℝ ℂ) *
        P.submatrix id (pairEquiv m) = diagonal (fun x => lN Ω (pairEquiv m x)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, hQP, submatrix_one_equiv]
  · rw [← submatrix_mul _ _ _ _ _ (pairEquiv m).bijective, hPQ, submatrix_id_id]
  · ext x y
    have h := congrFun (congrFun hA (pairEquiv m x)) (pairEquiv m y)
    simp only [Matrix.mul_apply, submatrix_apply, id] at h ⊢
    rw [h, diagonal_apply, diagonal_apply]
    simp only [(pairEquiv m).injective.eq_iff]
    rfl

omit [Fintype n] [DecidableEq n] in
/-- The pair multipliers are `1`, the others are not. -/
@[tmio T, powerlib_foundation] private theorem net_mult {Ω : n → ℝ} (hΩ : ∀ k, 0 < Ω k) {m : n}
    (hN2 : ∀ k, k ≠ m → cexp ((Ω k * (2 * Real.pi / Ω m) : ℝ) * I) ≠ 1) (x : n ⊕ n) :
    cexp ((2 * Real.pi / Ω m : ℝ) * lN Ω x) = 1 ↔ x = Sum.inl m ∨ x = Sum.inr m := by
  have hm := (hΩ m).ne'
  have h1 : cexp ((Ω m * (2 * Real.pi / Ω m) : ℝ) * I) = 1 := by
    rw [show Ω m * (2 * Real.pi / Ω m) = 2 * Real.pi by field_simp]
    push_cast
    exact Complex.exp_two_pi_mul_I
  rcases x with k | k
  · have e : ((2 * Real.pi / Ω m : ℝ) : ℂ) * lN Ω (Sum.inl k) =
        ((Ω k * (2 * Real.pi / Ω m) : ℝ) : ℂ) * I := by simp [lN]; ring
    rw [e]
    by_cases hk : k = m
    · subst hk; exact iff_of_true h1 (Or.inl rfl)
    · exact iff_of_false (hN2 k hk) (by simp [hk])
  · have e : ((2 * Real.pi / Ω m : ℝ) : ℂ) * lN Ω (Sum.inr k) =
        -(((Ω k * (2 * Real.pi / Ω m) : ℝ) : ℂ) * I) := by simp [lN]; ring
    rw [e, Complex.exp_neg, inv_eq_one]
    by_cases hk : k = m
    · subst hk; exact iff_of_true h1 (Or.inr rfl)
    · exact iff_of_false (hN2 k hk) (by simp [hk])

/-- **The reduction of the network monodromy to the pair `m`, `m̄` and the remaining block**,
uniformly over a compact set `K` of detunings `a`: for small `ε` there are `Z₁` within `C'ε` of
`tongueN(a + s(m), a₂(m), d_mm/2)` and `Z₂` within `C'ε` of the block `N̂₂₂` of the other
modes; every root `y` of `det(y − Z₁)` gives the Floquet multiplier `1 + Tε²y`, and every
Floquet multiplier is either of this form or an eigenvalue of `E(I + Tε²Z₂)`, `E = diag(e^{Tλ_z})`
(`T = 2π/Ω_m`). -/
@[tmio T, powerlib_foundation]
theorem network_pair {L : Matrix n n ℝ} {Pm : Matrix n n ℂ} (hP : Pmᵀ = Pm)
    (hPr : Pm.map (starRingEnd ℂ) = Pm) (Dh : Matrix n n ℝ) {Ω : n → ℝ} (hΩ : ∀ k, 0 < Ω k)
    {v : n → n → ℂ} (hvv : ∀ k, star (v k) ⬝ᵥ v k = 1) (hvr : ∀ k, star (v k) = v k)
    {P Q : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hA : Q * (stateMatrix L 0).map (algebraMap ℝ ℂ) * P =
      diagonal (fun i => ((Sum.elim Ω (fun k => -Ω k) i : ℝ) : ℂ) * I))
    (hPl : ∀ k, (fun x => P x (Sum.inl k)) = modeVec (Ω k) (v k))
    (hPr' : ∀ k, (fun x => P x (Sum.inr k)) = star (modeVec (Ω k) (v k)))
    (hQl : ∀ k, Q (Sum.inl k) = kreinLeft (-J n ℂ) (modeVec (Ω k) (v k)))
    (hQr : ∀ k, Q (Sum.inr k) = star (kreinLeft (-J n ℂ) (modeVec (Ω k) (v k))))
    {m : n} (hN1 : ∀ k l, Ω k + Ω l ≠ Ω m ∧ Ω k - Ω l ≠ Ω m)
    (hN2 : ∀ k, k ≠ m → cexp ((Ω k * (2 * Real.pi / Ω m) : ℝ) * I) ≠ 1)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C' ε₀ : ℝ, 0 < ε₀ ∧ ∀ a ∈ K, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ (Z₁ : Matrix (Fin 2) (Fin 2) ℂ) (Z₂ : Matrix (Rest m) (Rest m) ℂ),
        ‖Z₁ - tongueN (a + secondShift Ω (coupling Pm v) m)
          (secondHalfWidth Ω (coupling Pm v) m)
          (coupling (Dh.map (algebraMap ℝ ℂ)) v m m / 2)‖ ≤ C' * ε ∧
        ‖Z₂ - (netData L Pm Dh Ω P Q m a).Nhat.toBlocks₂₂‖ ≤ C' * ε ∧
        (∀ y : ℂ, (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Z₁).det = 0 →
          ∃ w : n ⊕ n → ℂ, w ≠ 0 ∧ (Periodic.monodromy (physJ (stateMatrix L 0) 0
            (modMatrix Pm) (fun _ _ => fromBlocks 0 0 0 (-Dh)) (Ω m + ε ^ 2 * a) ε)
            (2 * Real.pi / (Ω m + ε ^ 2 * a)) 0).map (algebraMap ℝ ℂ) *ᵥ w =
            (1 + ((2 * Real.pi / Ω m * ε ^ 2 : ℝ) : ℂ) * y) • w) ∧
        ∀ (μ : ℂ) (w : n ⊕ n → ℂ), w ≠ 0 → (Periodic.monodromy (physJ (stateMatrix L 0) 0
            (modMatrix Pm) (fun _ _ => fromBlocks 0 0 0 (-Dh)) (Ω m + ε ^ 2 * a) ε)
            (2 * Real.pi / (Ω m + ε ^ 2 * a)) 0).map (algebraMap ℝ ℂ) *ᵥ w = μ • w →
          (∃ y : ℂ, (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Z₁).det = 0 ∧
            μ = 1 + ((2 * Real.pi / Ω m * ε ^ 2 : ℝ) : ℂ) * y) ∨
          ∃ u : Rest m → ℂ, u ≠ 0 ∧ (diagonal (fun z : Rest m =>
            cexp ((2 * Real.pi / Ω m : ℝ) * lN Ω z.1)) *
            (1 + ((2 * Real.pi / Ω m * ε ^ 2 : ℝ) : ℂ) • Z₂)) *ᵥ u = μ • u := by
  have hω := hΩ m
  obtain ⟨hLR, hRL, hΛ⟩ := frame_reindex hPQ hQP hA m
  set Qe := Q.submatrix (pairEquiv m) id with hQe
  set Pe := P.submatrix id (pairEquiv m) with hPe
  obtain ⟨R0, hR0⟩ := hK.isBounded.exists_norm_le
  obtain ⟨ε2, C2, hε2, hbd⟩ := SecondTongue.detunedRem2_bound (stateMatrix L 0) 0 (modMatrix Pm)
    (Rm := fun _ _ => 0) (CR := 0) hω one_pos (fun _ _ _ => continuous_const)
    (fun _ _ _ _ => by simp) R0 ‖(fromBlocks 0 0 0 (-Dh) : Matrix (n ⊕ n) (n ⊕ n) ℝ)‖
  set d := netData L Pm Dh Ω P Q m 0 with hd
  set nf : ℝ → Unit → Matrix (Fin 2 ⊕ Rest m) (Fin 2 ⊕ Rest m) ℂ := fun a _ => Qe *
    (fromBlocks 0 0 0 (-Dh) - (a / Ω m) • stateMatrix L 0).map (algebraMap ℝ ℂ) * Pe with hnf
  have hn : ∀ b ∈ d.K₂, Continuous fun a => nf a b := fun _ _ =>
    (continuous_const.matrix_mul ((continuous_const.sub
      ((continuous_id.div_const (Ω m)).smul continuous_const)).matrix_map
        (continuous_algebraMap ℝ ℂ))).matrix_mul continuous_const
  have hdl : d.lam = fun x => lN Ω (pairEquiv m x) := rfl
  have hdω : d.ω = Ω m := rfl
  have hc : ∀ i, cexp ((2 * Real.pi / d.ω : ℝ) * d.lam (Sum.inl i)) = 1 := by
    intro i
    rw [hdl, hdω, net_mult hΩ hN2]
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hnr : ∀ z, cexp ((2 * Real.pi / d.ω : ℝ) * d.lam (Sum.inr z)) ≠ 1 := by
    intro z
    rw [hdl, hdω, Ne, net_mult hΩ hN2]
    exact fun h => h.elim z.2.1 z.2.2
  have hM : d.Mhat = 0 := by
    rw [hd, netData_eq hPr Dh hΩ hvv hvr hPl hPr' hQl hQr]
    exact pump_Mhat_eq_zero _ _ _ _ _ _ _ fun k l => net_h1 hΩ hN1 _ _
  obtain ⟨C', ε₀, hε₀, hCl⟩ := cluster_family d hω (by simp) hc hnr hM hn hK (‖Qe‖ * C2 * ‖Pe‖)
  refine ⟨C', min ε₀ ε2, lt_min hε₀ hε2, fun a ha ε hε0 hεε => ?_⟩
  have hεa : ε ≤ ε₀ := hεε.trans (min_le_left _ _)
  have hεb : ε ≤ ε2 := hεε.trans (min_le_right _ _)
  have ha1 : |a| ≤ R0 := (hR0 a ha)
  obtain ⟨hpos, hcont, hbd'⟩ := hbd a ha1
  obtain ⟨hp, -, -⟩ := hpos ε hε0 hεb
  have hp0 : 0 < Ω m + ε ^ 2 * a := by linarith
  have hm := SecondTongue.monodromy_detuned2 (stateMatrix L 0) 0 (modMatrix Pm)
    (fromBlocks 0 0 0 (-Dh)) (fun _ _ => 0) hω hp0 continuous_const
  simp only [smul_zero, add_zero] at hm
  rw [hm]
  have hRc : Continuous fun s => fromBlocks 0 0 0 (-Dh) - (a / Ω m) • stateMatrix L 0 +
      ε • SecondTongue.detunedRem2 (stateMatrix L 0) 0 (modMatrix Pm) (fromBlocks 0 0 0 (-Dh))
        (fun _ _ => 0) (Ω m) a ε s :=
    continuous_const.add ((hcont _ ε hε0 hεb).const_smul ε)
  obtain ⟨Y, hY0, hY, hiff⟩ := SecondOrderAveraging.physJ_modal Qe Pe hLR hRL hΛ
    0 (modMatrix Pm) (Ω m) (Finset.univ : Finset Unit) (fun _ => 0)
    (fun _ => (fromBlocks 0 0 0 (-Dh) - (a / Ω m) • stateMatrix L 0).map (algebraMap ℝ ℂ))
    (Rm := fun ε s => fromBlocks 0 0 0 (-Dh) - (a / Ω m) • stateMatrix L 0 +
      ε • SecondTongue.detunedRem2 (stateMatrix L 0) 0 (modMatrix Pm) (fromBlocks 0 0 0 (-Dh))
        (fun _ _ => 0) (Ω m) a ε s) (ε := ε) hRc
    (R₃ := fun t => (SecondTongue.detunedRem2 (stateMatrix L 0) 0 (modMatrix Pm)
      (fromBlocks 0 0 0 (-Dh)) (fun _ _ => 0) (Ω m) a ε t).map (algebraMap ℝ ℂ))
    (fun t => by
      ext i j
      simp [SecondOrderAveraging.trig]) (2 * Real.pi / Ω m)
  have hR : ∀ t ∈ Icc 0 (2 * Real.pi / d.ω), ‖Qe *
      (SecondTongue.detunedRem2 (stateMatrix L 0) 0 (modMatrix Pm) (fromBlocks 0 0 0 (-Dh))
        (fun _ _ => 0) (Ω m) a ε t).map (algebraMap ℝ ℂ) * Pe‖ ≤ ‖Qe‖ * C2 * ‖Pe‖ := fun t _ => by
    refine (linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ((linfty_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (norm_nonneg _))
    rw [LTI.norm_map_algebraMap]
    exact hbd' _ le_rfl ε hε0 hεb t
  obtain ⟨Z₁, Z₂, hZ₁, hZ₂, h1, h2⟩ := hCl a ha ε hε0 hεa _ hR Y hY0 hY
  refine ⟨Z₁, Z₂, ?_, hZ₂, fun y hy => ?_, fun μ w hw hμw => ?_⟩
  · rw [← netData_Nhat_pair hP hPr Dh hΩ hvv hvr hA hPl hPr' hQl hQr hN1]
    exact hZ₁
  · obtain ⟨u, hu, hYu⟩ := h1 y hy
    obtain ⟨w, hw, hMw⟩ := (hiff _).2 ⟨u, hu, hYu⟩
    exact ⟨w, hw, by rw [hMw, one_mul]; rfl⟩
  · obtain ⟨u, hu, hYu⟩ := (hiff μ).1 ⟨w, hw, hμw⟩
    rcases h2 μ u hu hYu with ⟨y, hy, hμ⟩ | ⟨u', hu', hS⟩
    · exact Or.inl ⟨y, hy, by rw [hμ, one_mul]; rfl⟩
    · exact Or.inr ⟨u', hu', hS⟩

omit [Fintype n] [DecidableEq n] in
/-- `T λ_x = (±Ω_k T) j`. -/
@[tmio T, powerlib_foundation] private theorem ofReal_mul_lN (Ω : n → ℝ) (T : ℝ) (x : n ⊕ n) :
    (T : ℂ) * lN Ω x = ((Sum.elim Ω (fun k => -Ω k) x * T : ℝ) : ℂ) * I := by
  simp only [lN]; push_cast; ring

omit [Fintype n] [DecidableEq n] in
/-- The multipliers `e^{Tλ_x}` lie on the unit circle. -/
@[tmio T, powerlib_foundation]
private theorem norm_exp_lN (Ω : n → ℝ) (T : ℝ) (x : n ⊕ n) : ‖cexp ((T : ℂ) * lN Ω x)‖ = 1 := by
  rw [ofReal_mul_lN]; exact Complex.norm_exp_ofReal_mul_I _

omit [Fintype n] [DecidableEq n] in
/-- Under the non-resonance condition `N3` the multipliers of the other modes are distinct. -/
@[tmio T, powerlib_foundation] private theorem rest_mult_ne {Ω : n → ℝ} {m : n} {T : ℝ}
    (hN3 : ∀ k l, k ≠ m → l ≠ m → cexp (((Ω k + Ω l) * T : ℝ) * I) ≠ 1 ∧
      (k ≠ l → cexp (((Ω k - Ω l) * T : ℝ) * I) ≠ 1)) {z z' : Rest m} (h : z ≠ z') :
    cexp ((T : ℂ) * lN Ω z.1) ≠ cexp ((T : ℂ) * lN Ω z'.1) := by
  rw [ofReal_mul_lN, ofReal_mul_lN, Ne, KreinGroups.exp_eq_iff]
  obtain ⟨x, hx1, hx2⟩ := z
  obtain ⟨y, hy1, hy2⟩ := z'
  have hxy : x ≠ y := fun h' => h (Subtype.ext h')
  have hneg : ∀ r : ℝ, cexp ((r * T : ℝ) * I) = (cexp (((-r) * T : ℝ) * I))⁻¹ := fun r => by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  rcases x with k | k <;> rcases y with l | l
  · have hk : k ≠ m := fun e => hx1 (by rw [e])
    have hl : l ≠ m := fun e => hy1 (by rw [e])
    simpa using (hN3 k l hk hl).2 fun e => hxy (by rw [e])
  · have hk : k ≠ m := fun e => hx1 (by rw [e])
    have hl : l ≠ m := fun e => hy2 (by rw [e])
    simpa using (hN3 k l hk hl).1
  · have hk : k ≠ m := fun e => hx2 (by rw [e])
    have hl : l ≠ m := fun e => hy1 (by rw [e])
    intro e
    refine (hN3 k l hk hl).1 ?_
    rw [hneg, show -(Ω k + Ω l) = Sum.elim Ω (fun k => -Ω k) (Sum.inr k) -
      Sum.elim Ω (fun k => -Ω k) (Sum.inl l) by simp; ring, e, inv_one]
  · have hk : k ≠ m := fun e => hx2 (by rw [e])
    have hl : l ≠ m := fun e => hy2 (by rw [e])
    intro e
    refine (hN3 l k hl hk).2 (fun e' => hxy (by rw [e'])) ?_
    rw [show Ω l - Ω k = Sum.elim Ω (fun k => -Ω k) (Sum.inr k) -
      Sum.elim Ω (fun k => -Ω k) (Sum.inr l) by simp; ring, e]

/-- The second-order slow flow of the network is continuous in the detuning `a`. -/
@[tmio T, powerlib_foundation]
private theorem continuous_netData_Nhat (L : Matrix n n ℝ) (Pm : Matrix n n ℂ) (Dh : Matrix n n ℝ)
    (Ω : n → ℝ) (P Q : Matrix (n ⊕ n) (n ⊕ n) ℂ) (m : n) :
    Continuous fun a => (netData L Pm Dh Ω P Q m a).Nhat := by
  set nf : ℝ → Unit → Matrix (Fin 2 ⊕ Rest m) (Fin 2 ⊕ Rest m) ℂ := fun a _ =>
    Q.submatrix (pairEquiv m) id * (fromBlocks 0 0 0 (-Dh) - (a / Ω m) • stateMatrix L 0).map
      (algebraMap ℝ ℂ) * P.submatrix id (pairEquiv m) with hnf
  have hn : ∀ b ∈ (netData L Pm Dh Ω P Q m 0).K₂, Continuous fun a => nf a b := fun _ _ =>
    (continuous_const.matrix_mul ((continuous_const.sub
      ((continuous_id.div_const (Ω m)).smul continuous_const)).matrix_map
        (continuous_algebraMap ℝ ℂ))).matrix_mul continuous_const
  have e : (fun a => (netData L Pm Dh Ω P Q m a).Nhat) =
      fun a => ((netData L Pm Dh Ω P Q m 0).withN (nf a)).Nhat :=
    funext fun a => congrArg Data.Nhat (netData_withN L Pm Dh Ω P Q m a)
  rw [e]
  set d := netData L Pm Dh Ω P Q m 0
  have h := Data.continuous_Nhat (lam := fun _ : ℝ => d.lam) (K := d.K) (f := d.f)
    (m := fun _ => d.m) (f₂ := d.f₂) (ω := d.ω) continuous_const (fun _ _ => continuous_const)
    hn (fun _ _ _ _ _ h => h)
  simpa only [Data.fam_withN] using h

/-- **Inside the second tongue of the mode `m` of a network the system is Floquet-unstable,**
uniformly over a compact set of detunings: if `(a + s(m))² + (d_mm/2)² < a₂(m)²` for all `a ∈ K`
(and `d_mm ≥ 0`), then for all small `ε` the system pumped at `Ω_m + ε²a` is unstable. -/
@[tmio T, powerlib_foundation]
theorem network_tongue_unstable {L : Matrix n n ℝ} (hL : Lᵀ = L) {Pm : Matrix n n ℂ}
    (hP : Pmᵀ = Pm) (hPr : Pm.map (starRingEnd ℂ) = Pm) (Dh : Matrix n n ℝ) {Ω : n → ℝ}
    (hΩ : ∀ k, 0 < Ω k) {v : n → n → ℂ}
    (hv : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0) (hvr : ∀ k, star (v k) = v k)
    (hLv : ∀ k, Linear.complexify L *ᵥ v k = (Ω k : ℂ) ^ 2 • v k) {m : n}
    (hN1 : ∀ k l, Ω k + Ω l ≠ Ω m ∧ Ω k - Ω l ≠ Ω m)
    (hN2 : ∀ k, k ≠ m → cexp ((Ω k * (2 * Real.pi / Ω m) : ℝ) * I) ≠ 1)
    (hσ : 0 ≤ coupling (Dh.map (algebraMap ℝ ℂ)) v m m) {K : Set ℝ} (hK : IsCompact K)
    (hin : ∀ a ∈ K, (a + secondShift Ω (coupling Pm v) m) ^ 2 +
      (coupling (Dh.map (algebraMap ℝ ℂ)) v m m / 2) ^ 2 <
        secondHalfWidth Ω (coupling Pm v) m ^ 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ K, Periodic.FloquetUnstable
      (physJ (stateMatrix L 0) 0 (modMatrix Pm) (fun _ _ => fromBlocks 0 0 0 (-Dh))
        (Ω m + ε ^ 2 * a) ε) (2 * Real.pi / (Ω m + ε ^ 2 * a)) := by
  obtain ⟨P, Q, hPQ, hQP, hA, -, hPl, hPr', hQl, hQr⟩ := KreinGroups.network_frame hL hΩ hv hvr hLv
  have hvv : ∀ k, star (v k) ⬝ᵥ v k = 1 := fun k => by rw [hv]; simp
  obtain ⟨C', ε₀, hε₀, hpair⟩ := network_pair hP hPr Dh hΩ hvv hvr hPQ hQP hA hPl hPr' hQl hQr
    hN1 hN2 hK
  set c := secondHalfWidth Ω (coupling Pm v) m
  set k := secondShift Ω (coupling Pm v) m
  set σ := coupling (Dh.map (algebraMap ℝ ℂ)) v m m / 2
  have hσ0 : 0 ≤ σ := by positivity
  obtain ⟨κ, hκ, hκK⟩ := hK.exists_forall_le' (f := fun a : ℝ => √(c ^ 2 - (a + k) ^ 2) - σ)
    (by fun_prop) (a := 0) (fun a ha => by
      have h := hin a ha
      have : σ < √(c ^ 2 - (a + k) ^ 2) := (Real.lt_sqrt hσ0).2 (by linarith)
      linarith)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun a : ℝ => |a + k| + |c| + |σ|) (by fun_prop)
  have hB0 : ∀ a ∈ K, |a + k| + |c| + |σ| ≤ B := fun a ha => (le_abs_self _).trans (hB a ha)
  filter_upwards [Ioo_mem_nhdsGT hε₀, SecondTongue.eventually_le_of_continuous
      (f := fun ε => |C'| * ε * (1 + (4 * |B| + 2) / κ)) (by fun_prop) (by simp) (half_pos hκ),
    SecondTongue.eventually_le_of_continuous (f := fun ε => |C'| * ε) (by fun_prop) (by simp)
      one_pos] with ε ⟨hε0, hεε⟩ hs1 hs2 a ha
  obtain ⟨Z, -, hZ, -, h1, -⟩ := hpair a ha ε hε0 hεε.le
  have hZ' : ‖Z - tongueN (a + k) c σ‖ ≤ |C'| * ε :=
    hZ.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hε0.le)
  have hd : 0 ≤ c ^ 2 - (a + k) ^ 2 := by nlinarith [hin a ha, sq_nonneg σ]
  have hδ : |C'| * ε * (1 + (4 * (|a + k| + |c| + |σ|) + 2) / κ) ≤ κ / 2 := by
    refine le_trans ?_ hs1
    have := hB0 a ha
    gcongr
    exact this.trans (le_abs_self _)
  obtain ⟨y, hy, hre⟩ := SecondTongue.tongue_root_unstable hZ' hs2 le_rfl hκ hσ0
    (Real.sq_sqrt hd) (by linarith [hκK a ha]) hδ
  obtain ⟨w, hw, hMw⟩ := h1 y hy
  refine ⟨_, LTI.mem_spectrum_iff_exists_eigvec.2 ⟨w, hw, hMw⟩, ?_⟩
  refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
  have hτ : 0 < 2 * Real.pi / Ω m * ε ^ 2 := by have := hΩ m; positivity
  have : 0 < (2 * Real.pi / Ω m * ε ^ 2) * y.re := mul_pos hτ (by linarith)
  linarith

/-- **Outside the second tongue, with damping on every mode, all Floquet multipliers lie inside
the unit disc,** uniformly over a compact set of detunings: if `d_kk > 0` for all `k` and
`a₂(m)² < (a + s(m))² + (d_mm/2)²` for all `a ∈ K`, then for all small `ε` every multiplier has
`|μ| < 1`. -/
@[tmio T, powerlib_foundation]
theorem network_tongue_damped {L : Matrix n n ℝ} (hL : Lᵀ = L) {Pm : Matrix n n ℂ}
    (hP : Pmᵀ = Pm) (hPr : Pm.map (starRingEnd ℂ) = Pm) (Dh : Matrix n n ℝ) {Ω : n → ℝ}
    (hΩ : ∀ k, 0 < Ω k) {v : n → n → ℂ}
    (hv : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0) (hvr : ∀ k, star (v k) = v k)
    (hLv : ∀ k, Linear.complexify L *ᵥ v k = (Ω k : ℂ) ^ 2 • v k) {m : n}
    (hN1 : ∀ k l, Ω k + Ω l ≠ Ω m ∧ Ω k - Ω l ≠ Ω m)
    (hN2 : ∀ k, k ≠ m → cexp ((Ω k * (2 * Real.pi / Ω m) : ℝ) * I) ≠ 1)
    (hN3 : ∀ k l, k ≠ m → l ≠ m → cexp (((Ω k + Ω l) * (2 * Real.pi / Ω m) : ℝ) * I) ≠ 1 ∧
      (k ≠ l → cexp (((Ω k - Ω l) * (2 * Real.pi / Ω m) : ℝ) * I) ≠ 1))
    (hdamp : ∀ k, 0 < coupling (Dh.map (algebraMap ℝ ℂ)) v k k) {K : Set ℝ} (hK : IsCompact K)
    (hout : ∀ a ∈ K, secondHalfWidth Ω (coupling Pm v) m ^ 2 <
      (a + secondShift Ω (coupling Pm v) m) ^ 2 +
        (coupling (Dh.map (algebraMap ℝ ℂ)) v m m / 2) ^ 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ K, ∀ (μ : ℂ) (w : n ⊕ n → ℂ), w ≠ 0 →
      (Periodic.monodromy (physJ (stateMatrix L 0) 0 (modMatrix Pm)
        (fun _ _ => fromBlocks 0 0 0 (-Dh)) (Ω m + ε ^ 2 * a) ε)
        (2 * Real.pi / (Ω m + ε ^ 2 * a)) 0).map (algebraMap ℝ ℂ) *ᵥ w = μ • w → ‖μ‖ < 1 := by
  obtain ⟨P, Q, hPQ, hQP, hA, -, hPl, hPr', hQl, hQr⟩ := KreinGroups.network_frame hL hΩ hv hvr hLv
  have hvv : ∀ k, star (v k) ⬝ᵥ v k = 1 := fun k => by rw [hv]; simp
  obtain ⟨C', ε₀, hε₀, hpair⟩ := network_pair hP hPr Dh hΩ hvv hvr hPQ hQP hA hPl hPr' hQl hQr
    hN1 hN2 hK
  set c := secondHalfWidth Ω (coupling Pm v) m
  set k := secondShift Ω (coupling Pm v) m
  set dd := coupling (Dh.map (algebraMap ℝ ℂ)) v
  set σ := dd m m / 2
  set T := 2 * Real.pi / Ω m with hT
  have hT0 : 0 < T := by have := hΩ m; positivity
  have hσ : 0 < σ := by have := hdamp m; positivity
  have : Nonempty n := ⟨m⟩
  obtain ⟨k0, hk0⟩ := Finite.exists_min (fun k => dd k k)
  set δ0 := dd k0 k0
  have hδ0 : 0 < δ0 := hdamp k0
  obtain ⟨κ, hκ, hκK⟩ := hK.exists_forall_le'
    (f := fun a : ℝ => σ - √(max (c ^ 2 - (a + k) ^ 2) 0)) (by fun_prop) (a := 0)
    (fun a ha => by
      have h := hout a ha
      have : √(max (c ^ 2 - (a + k) ^ 2) 0) < σ := by
        rw [Real.sqrt_lt' hσ]
        exact max_lt (by linarith) (by positivity)
      linarith)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun a : ℝ => |a + k| + |c| + |σ|) (by fun_prop)
  obtain ⟨BN, hBN⟩ := hK.exists_bound_of_continuousOn
    (f := fun a : ℝ => tongueN (a + k) c σ)
    (SecondTongue.continuous_tongueN (by fun_prop) continuous_const continuous_const).continuousOn
  obtain ⟨BR, hBR⟩ := hK.exists_bound_of_continuousOn
    (continuous_netData_Nhat L Pm Dh Ω P Q m).continuousOn
  have hB0 : ∀ a ∈ K, |a + k| + |c| + |σ| ≤ |B| := fun a ha =>
    (le_abs_self _).trans ((hB a ha).trans (le_abs_self _))
  filter_upwards [Ioo_mem_nhdsGT hε₀, SecondTongue.eventually_le_of_continuous
      (f := fun ε => |C'| * ε + √((4 * |B| + 2) * (|C'| * ε))) (by fun_prop) (by simp)
      (half_pos hκ),
    SecondTongue.eventually_le_of_continuous (f := fun ε => |C'| * ε) (by fun_prop) (by simp)
      one_pos,
    SecondTongue.eventually_le_of_continuous (f := fun ε => T * ε ^ 2 * (|BN| + 1) ^ 2)
      (by fun_prop) (by simp) (half_pos (half_pos hκ)),
    SecondTongue.eventually_le_of_continuous (f := fun ε => |C'| * ε) (by fun_prop) (by simp)
      (show 0 < δ0 / 4 by positivity),
    SecondTongue.eventually_le_of_continuous (f := fun ε => T * ε ^ 2 * (|BR| + 1) ^ 2)
      (by fun_prop) (by simp) (show 0 < δ0 / 8 by positivity)]
    with ε ⟨hε0, hεε⟩ hs1 hs2 hs3 hs4 hs5 a ha μ w hw hμw
  obtain ⟨Z, Z₂, hZ, hZ₂, -, h2⟩ := hpair a ha ε hε0 hεε.le
  have hτ : 0 < T * ε ^ 2 := by positivity
  rcases h2 μ w hw hμw with ⟨y, hy, rfl⟩ | ⟨u, hu, hSu⟩
  · -- the pair
    have hZ' : ‖Z - tongueN (a + k) c σ‖ ≤ |C'| * ε :=
      hZ.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hε0.le)
    have hre := SecondTongue.tongue_root_re_le hZ' hs2 (hB0 a ha) hy
    have hsq : √((4 * (|a + k| + |c| + |σ|) + 2) * (|C'| * ε)) ≤
        √((4 * |B| + 2) * (|C'| * ε)) := by
      gcongr
      exact hB0 a ha
    have hre' : y.re ≤ -(κ / 2) := by
      have := hκK a ha
      linarith
    have hy' : ‖y‖ ≤ |BN| + 1 := by
      refine (SecondTongue.norm_le_of_det hy).trans ?_
      have h1 : ‖Z‖ ≤ ‖tongueN (a + k) c σ‖ + |C'| * ε := by
        have := norm_add_le (Z - tongueN (a + k) c σ) (tongueN (a + k) c σ)
        rw [sub_add_cancel] at this
        linarith
      linarith [(hBN a ha).trans (le_abs_self BN)]
    exact SecondTongue.norm_one_add_lt_one hτ hre' hy' (by linarith)
  · -- the other modes
    set N₂ := (netData L Pm Dh Ω P Q m a).Nhat.toBlocks₂₂ with hN₂
    have hND : ∀ z z', z ≠ z' → N₂ z z' = 0 := fun z z' h =>
      Nhat_eq_zero (netData L Pm Dh Ω P Q m a) (i := Sum.inr z) (j := Sum.inr z') (hΩ m).ne'
        (rest_mult_ne hN3 h)
    set τ : ℂ := ((T * ε ^ 2 : ℝ) : ℂ) with hτc
    set Ez : Rest m → ℂ := fun z => cexp ((T : ℂ) * lN Ω z.1) with hEz
    set dz : Rest m → ℂ := fun z => Ez z * (1 + τ * N₂ z z) with hdz
    have hdiag : diagonal Ez * (1 + τ • N₂) = diagonal dz := by
      ext z z'
      by_cases h : z = z'
      · subst h; simp [hdz, diagonal_mul]
      · simp [diagonal_mul, h, hND z z' h]
    obtain ⟨z, hz⟩ := exists_near_diagonal dz hu hSu
    have hsub : diagonal Ez * (1 + τ • Z₂) - diagonal dz = diagonal Ez * (τ • (Z₂ - N₂)) := by
      rw [← hdiag, ← Matrix.mul_sub, smul_sub]
      congr 1
      abel
    have hE : ‖(diagonal Ez : Matrix (Rest m) (Rest m) ℂ)‖ ≤ 1 := by
      rw [linfty_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun z => (norm_exp_lN Ω T z.1).le
    have hτn : ‖τ‖ = T * ε ^ 2 := by rw [hτc, Complex.norm_real, Real.norm_of_nonneg hτ.le]
    have hZ₂' : ‖Z₂ - N₂‖ ≤ |C'| * ε :=
      hZ₂.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hε0.le)
    have hμz : ‖μ - dz z‖ ≤ T * ε ^ 2 * (|C'| * ε) := by
      refine hz.trans ?_
      rw [hsub]
      refine (norm_mul_le _ _).trans ?_
      rw [norm_smul, hτn]
      calc ‖(diagonal Ez : Matrix (Rest m) (Rest m) ℂ)‖ * (T * ε ^ 2 * ‖Z₂ - N₂‖) ≤
          1 * (T * ε ^ 2 * (|C'| * ε)) := by gcongr
        _ = T * ε ^ 2 * (|C'| * ε) := one_mul _
    have hE1 : ‖Ez z‖ = 1 := norm_exp_lN Ω T z.1
    have hE0 : Ez z ≠ 0 := Complex.exp_ne_zero _
    have hτ0 : τ ≠ 0 := by rw [hτc]; exact_mod_cast hτ.ne'
    set y' := (μ / Ez z - 1) / τ with hy'
    have hμ : μ = Ez z * (1 + τ * y') := by rw [hy']; field_simp; ring
    have hyN : ‖y' - N₂ z z‖ ≤ |C'| * ε := by
      have e : y' - N₂ z z = (μ - dz z) / (Ez z * τ) := by
        rw [hy', hdz]; field_simp; ring
      rw [e, norm_div, norm_mul, hE1, one_mul, hτn, div_le_iff₀ hτ]
      linarith
    have hNre : (N₂ z z).re ≤ -(δ0 / 2) := by
      have h := netData_Nhat_rest hPr Dh hΩ hvv hvr hA hPl hPr' hQl hQr hN1 a z
      change ((netData L Pm Dh Ω P Q m a).Nhat (Sum.inr z) (Sum.inr z)).re ≤ _
      rw [h]
      have := hk0 (Sum.elim id id z.1)
      linarith
    have hre : y'.re ≤ -(δ0 / 4) := by
      have := (Complex.re_le_norm (y' - N₂ z z)).trans hyN
      rw [Complex.sub_re] at this
      linarith
    have hNn : ‖N₂ z z‖ ≤ |BR| := (LTI.entry_le_opNorm _ z z).trans
      (((BlockAveraging.norm_toBlocks_le _).2.2.2).trans ((hBR a ha).trans (le_abs_self _)))
    have hyn : ‖y'‖ ≤ |BR| + 1 := by
      have := norm_le_insert' y' (N₂ z z)
      linarith [norm_sub_rev y' (N₂ z z)]
    rw [hμ, norm_mul, hE1, one_mul]
    exact SecondTongue.norm_one_add_lt_one hτ hre hyn (by linarith)


/-- The reindexed network monodromy preserves the diagonal Krein form `diag(±2Ω_k)`. -/
@[tmio T, powerlib_foundation]
private theorem net_form {L : Matrix n n ℝ} (hL : Lᵀ = L) {Pm : Matrix n n ℂ} (hP : Pmᵀ = Pm)
    {Ω : n → ℝ}
    {P Q : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hPQ : P * Q = 1)
    (hG : Pᴴ * ((-I) • (-Matrix.J n ℝ).map (algebraMap ℝ ℂ)) * P =
      diagonal (fun i => ((Sum.elim (fun k => 2 * Ω k) (fun k => -(2 * Ω k)) i : ℝ) : ℂ)))
    (m : n) (ω ε T : ℝ) :
    (Q.submatrix (pairEquiv m) id * (Periodic.monodromy (physJ (stateMatrix L 0) 0 (modMatrix Pm)
      (fun _ _ => 0) ω ε) T 0).map (algebraMap ℝ ℂ) * P.submatrix id (pairEquiv m))ᴴ *
      diagonal (fun x => ((Sum.elim (fun k => 2 * Ω k) (fun k => -(2 * Ω k))
        (pairEquiv m x) : ℝ) : ℂ)) *
      (Q.submatrix (pairEquiv m) id * (Periodic.monodromy (physJ (stateMatrix L 0) 0
        (modMatrix Pm) (fun _ _ => 0) ω ε) T 0).map (algebraMap ℝ ℂ) *
        P.submatrix id (pairEquiv m)) =
      diagonal (fun x => ((Sum.elim (fun k => 2 * Ω k) (fun k => -(2 * Ω k))
        (pairEquiv m x) : ℝ) : ℂ)) := by
  set G0 : Matrix (n ⊕ n) (n ⊕ n) ℂ := (-I) • (-Matrix.J n ℝ).map (algebraMap ℝ ℂ)
  set Φ := (Periodic.monodromy (physJ (stateMatrix L 0) 0 (modMatrix Pm) (fun _ _ => 0) ω ε)
    T 0).map (algebraMap ℝ ℂ)
  set Qe := Q.submatrix (pairEquiv m) id
  set Pe := P.submatrix id (pairEquiv m)
  have hRL : Pe * Qe = 1 := by
    rw [← submatrix_mul _ _ _ _ _ (pairEquiv m).bijective, hPQ, submatrix_id_id]
  have hΦ : Φᴴ * G0 * Φ = G0 := KreinStrongStability.monodromy_preserves
    (CombinationDetuned.continuous_physJ _ _ _ _ continuous_const)
    (KreinGroups.network_hamiltonian hL hP ω ε) T
  have hSe : Peᴴ * G0 * Pe = diagonal (fun x => ((Sum.elim (fun k => 2 * Ω k)
      (fun k => -(2 * Ω k)) (pairEquiv m x) : ℝ) : ℂ)) := by
    have h := congrArg (fun A => A.submatrix (pairEquiv m) (pairEquiv m)) hG
    simp only [submatrix_diagonal_equiv] at h
    refine Eq.trans ?_ h
    rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_mul _ _ _ id _
      Function.bijective_id, submatrix_id_id, conjTranspose_submatrix]
  rw [← hSe]
  calc (Qe * Φ * Pe)ᴴ * (Peᴴ * G0 * Pe) * (Qe * Φ * Pe) =
      Peᴴ * (Φᴴ * ((Pe * Qe)ᴴ * G0 * (Pe * Qe)) * Φ) * Pe := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Peᴴ * G0 * Pe := by
        rw [hRL, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hΦ, Matrix.mul_assoc]

/-- The reindexed undamped network monodromy is `E(I + εN) + O(ε²)` with
`E = diag(e^{±jΩ_k T})`. -/
@[tmio T, powerlib_foundation]
private theorem net_monodromy_near {L : Matrix n n ℝ} (Pm : Matrix n n ℂ) {Ω : n → ℝ}
    (hΩ : ∀ k, 0 < Ω k) {P Q : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hA : Q * (stateMatrix L 0).map (algebraMap ℝ ℂ) * P =
      diagonal (fun i => ((Sum.elim Ω (fun k => -Ω k) i : ℝ) : ℂ) * I)) (m : n) (a : ℝ) :
    ∃ (N : Matrix (Fin 2 ⊕ Rest m) (Fin 2 ⊕ Rest m) ℂ) (C ε1 : ℝ), 0 < ε1 ∧
      ∀ ε, 0 < ε → ε ≤ ε1 →
        ‖Q.submatrix (pairEquiv m) id * (Periodic.monodromy (physJ (stateMatrix L 0) 0
          (modMatrix Pm) (fun _ _ => 0) (Ω m + ε ^ 2 * a) ε)
          (2 * Real.pi / (Ω m + ε ^ 2 * a)) 0).map (algebraMap ℝ ℂ) *
          P.submatrix id (pairEquiv m) - diagonal (fun x => cexp ((Sum.elim Ω (fun k => -Ω k)
            (pairEquiv m x) * (2 * Real.pi / Ω m) : ℝ) * I)) * (1 + (ε : ℂ) • N)‖ ≤
          C * ε ^ 2 := by
  have hω := hΩ m
  obtain ⟨hLR, hRL, hΛ⟩ := frame_reindex hPQ hQP hA m
  obtain ⟨ε2, C2, hε2, hbd⟩ := SecondTongue.detunedRem2_bound (stateMatrix L 0) 0 (modMatrix Pm)
    (Rm := fun _ _ => 0) (CR := 0) hω one_pos (fun _ _ _ => continuous_const)
    (fun _ _ _ _ => by simp) |a| 0
  obtain ⟨hpos, hcont, hbd'⟩ := hbd a le_rfl
  set Rm : ℝ → ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun ε s => 0 - (a / Ω m) • stateMatrix L 0 +
    ε • SecondTongue.detunedRem2 (stateMatrix L 0) 0 (modMatrix Pm) 0 (fun _ _ => 0) (Ω m) a ε s
    with hRm
  have hRc : ∀ ε, 0 < ε → ε ≤ ε2 → Continuous (Rm ε) := fun ε hε hε' =>
    continuous_const.add ((hcont 0 ε hε hε').const_smul ε)
  have hRb : ∀ ε, 0 < ε → ε ≤ ε2 → ∀ t, ‖Rm ε t‖ ≤ ‖(a / Ω m) • stateMatrix L 0‖ + C2 := by
    intro ε hε hε' t
    obtain ⟨-, -, hε1⟩ := hpos ε hε hε'
    refine (norm_add_le _ _).trans (add_le_add (by rw [zero_sub, norm_neg]) ?_)
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    have h := hbd' 0 (by simp) ε hε hε' t
    have hC2 : 0 ≤ C2 := (norm_nonneg _).trans h
    nlinarith
  obtain ⟨C, hC⟩ := KreinGroups.modal_monodromy_near hRL hLR hΛ
    (TwoToOne.continuous_modReal (modMatrix Pm) (Ω m)) (by positivity : 0 < 2 * Real.pi / Ω m)
    hRc hRb rfl
  refine ⟨Q.submatrix (pairEquiv m) id * (∫ s in (0 : ℝ)..2 * Real.pi / Ω m,
    expS (stateMatrix L 0) (-s) * modReal (modMatrix Pm) (Ω m) s *
      expS (stateMatrix L 0) s).map (algebraMap ℝ ℂ) * P.submatrix id (pairEquiv m), C, min 1 ε2,
    lt_min one_pos hε2, fun ε hε hε' => ?_⟩
  obtain ⟨hp, -, -⟩ := hpos ε hε (hε'.trans (min_le_right _ _))
  have hp0 : 0 < Ω m + ε ^ 2 * a := by linarith
  have hm := SecondTongue.monodromy_detuned2 (stateMatrix L 0) 0 (modMatrix Pm) 0
    (fun _ _ => 0) hω hp0 continuous_const
  simp only [smul_zero, add_zero] at hm
  rw [hm]
  have e : physJ (stateMatrix L 0) 0 (modMatrix Pm) (fun ε s => 0 - (a / Ω m) • stateMatrix L 0 +
      ε • SecondTongue.detunedRem2 (stateMatrix L 0) 0 (modMatrix Pm) 0 (fun _ _ => 0) (Ω m) a ε
        s) (Ω m) ε = fun t => stateMatrix L 0 + ε • modReal (modMatrix Pm) (Ω m) t +
      ε ^ 2 • Rm ε t := by
    funext t; simp [physJ, hRm]
  rw [e]
  exact hC ε hε hε'

/-- For `|μ − 1| ≤ 1/2`, the reflected point `(μ̄)⁻¹` satisfies `|(μ̄)⁻¹ − 1| ≤ 2|μ − 1|`. -/
@[tmio T, powerlib_foundation]
private theorem norm_star_inv_sub_one {μ : ℂ} (hμ : ‖μ - 1‖ ≤ 1 / 2) :
    ‖(star μ)⁻¹ - 1‖ ≤ 2 * ‖μ - 1‖ := by
  have hμn : 1 / 2 ≤ ‖μ‖ := by
    have := norm_sub_norm_le (1 : ℂ) μ
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hμ0 : star μ ≠ 0 := by
    intro h
    rw [star_eq_zero] at h
    rw [h, norm_zero] at hμn
    norm_num at hμn
  have e : (star μ)⁻¹ - 1 = -(star (μ - 1)) * (star μ)⁻¹ := by
    rw [star_sub, star_one]
    field_simp
    ring
  have hinv : ‖μ‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  rw [e, norm_mul, norm_neg, norm_inv, norm_star, norm_star]
  calc ‖μ - 1‖ * ‖μ‖⁻¹ ≤ ‖μ - 1‖ * 2 := mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
    _ = 2 * ‖μ - 1‖ := mul_comm _ _

/-- **Outside the second tongue, without damping, the network is Floquet-stable**: if
`a₂(m) < |a + s(m)|` and the non-resonance conditions `N1`–`N3` hold, then for all small `ε` every
Floquet multiplier lies on the unit circle and the powers of the monodromy are bounded. -/
@[tmio T, powerlib_foundation]
theorem network_tongue_stable {L : Matrix n n ℝ} (hL : Lᵀ = L) {Pm : Matrix n n ℂ}
    (hP : Pmᵀ = Pm) (hPr : Pm.map (starRingEnd ℂ) = Pm) {Ω : n → ℝ} (hΩ : ∀ k, 0 < Ω k)
    {v : n → n → ℂ} (hv : ∀ k k', star (v k) ⬝ᵥ v k' = if k = k' then 1 else 0)
    (hvr : ∀ k, star (v k) = v k) (hLv : ∀ k, Linear.complexify L *ᵥ v k = (Ω k : ℂ) ^ 2 • v k)
    {m : n} (hN1 : ∀ k l, Ω k + Ω l ≠ Ω m ∧ Ω k - Ω l ≠ Ω m)
    (hN2 : ∀ k, k ≠ m → cexp ((Ω k * (2 * Real.pi / Ω m) : ℝ) * I) ≠ 1)
    (hN3 : ∀ k l, k ≠ m → l ≠ m → cexp (((Ω k + Ω l) * (2 * Real.pi / Ω m) : ℝ) * I) ≠ 1 ∧
      (k ≠ l → cexp (((Ω k - Ω l) * (2 * Real.pi / Ω m) : ℝ) * I) ≠ 1))
    {a : ℝ} (hout : secondHalfWidth Ω (coupling Pm v) m < |a + secondShift Ω (coupling Pm v) m|) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ (μ : ℂ) (y : n ⊕ n → ℂ), y ≠ 0 → (Periodic.monodromy (physJ (stateMatrix L 0) 0
          (modMatrix Pm) (fun _ _ => 0) (Ω m + ε ^ 2 * a) ε)
          (2 * Real.pi / (Ω m + ε ^ 2 * a)) 0).map (algebraMap ℝ ℂ) *ᵥ y = μ • y → ‖μ‖ = 1) ∧
      ∃ C, ∀ (k : ℕ) (y : n ⊕ n → ℂ), ‖((Periodic.monodromy (physJ (stateMatrix L 0) 0
          (modMatrix Pm) (fun _ _ => 0) (Ω m + ε ^ 2 * a) ε)
          (2 * Real.pi / (Ω m + ε ^ 2 * a)) 0).map (algebraMap ℝ ℂ) ^ k) *ᵥ y‖ ≤ C * ‖y‖ := by
  obtain ⟨P, Q, hPQ, hQP, hA, hG, hPl, hPr', hQl, hQr⟩ := KreinGroups.network_frame hL hΩ hv hvr hLv
  have hvv : ∀ k, star (v k) ⬝ᵥ v k = 1 := fun k => by rw [hv]; simp
  have hω := hΩ m
  set T := 2 * Real.pi / Ω m with hT
  have hT0 : 0 < T := by positivity
  obtain ⟨hLR, hRL, -⟩ := frame_reindex hPQ hQP hA m
  set Qe := Q.submatrix (pairEquiv m) id with hQe
  set Pe := P.submatrix id (pairEquiv m) with hPe
  set Φ : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℂ := fun ε => (Periodic.monodromy (physJ (stateMatrix L 0) 0
    (modMatrix Pm) (fun _ _ => 0) (Ω m + ε ^ 2 * a) ε)
    (2 * Real.pi / (Ω m + ε ^ 2 * a)) 0).map (algebraMap ℝ ℂ) with hΦ
  set Mf : ℝ → Matrix (Fin 2 ⊕ Rest m) (Fin 2 ⊕ Rest m) ℂ := fun ε => Qe * Φ ε * Pe with hMf
  set s : Fin 2 ⊕ Rest m → ℝ := fun x =>
    Sum.elim (fun k => 2 * Ω k) (fun k => -(2 * Ω k)) (pairEquiv m x) with hs
  have hs0 : ∀ x, s x ≠ 0 := fun x => by
    simp only [hs]
    rcases pairEquiv m x with k | k <;> simp [(hΩ k).ne']
  set lam : Fin 2 ⊕ Rest m → ℂ := fun x =>
    cexp ((Sum.elim Ω (fun k => -Ω k) (pairEquiv m x) * T : ℝ) * I) with hlam
  have hlam1 : ∀ x, ‖lam x‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I _
  have hlamT : ∀ x, lam x = cexp ((T : ℂ) * lN Ω (pairEquiv m x)) := fun x => by
    rw [ofReal_mul_lN]
  have hlpair : ∀ w : Fin 2, lam (Sum.inl w) = 1 := by
    intro w
    rw [hlamT, net_mult hΩ hN2]
    fin_cases w
    exacts [Or.inl rfl, Or.inr rfl]
  have hlrest : ∀ z : Rest m, lam (Sum.inr z) ≠ 1 := fun z => by
    rw [hlamT, Ne, net_mult hΩ hN2]
    exact fun h => h.elim z.2.1 z.2.2
  have hrr : ∀ z z' : Rest m, z ≠ z' → lam (Sum.inr z) ≠ lam (Sum.inr z') := fun z z' h => by
    rw [hlamT, hlamT]
    exact rest_mult_ne hN3 h
  have hform : ∀ ε, (Mf ε)ᴴ * diagonal (fun x => (s x : ℂ)) * Mf ε =
      diagonal (fun x => (s x : ℂ)) := fun ε => net_form hL hP hPQ hG m _ ε _
  have hS0 : (diagonal (fun x => (s x : ℂ))).det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun x _ => by exact_mod_cast hs0 x
  obtain ⟨N, C, ε1, hε1, hnear⟩ := net_monodromy_near (L := L) Pm hΩ hPQ hQP hA m a
  have hM : ∀ ε, 0 < ε → ε ≤ ε1 → ‖Mf ε - diagonal lam * (1 + (ε : ℂ) • N)‖ ≤ C * ε ^ 2 :=
    hnear
  set η : ℝ := 1 / (2 * (Fintype.card (Fin 2 ⊕ Rest m) + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hrest : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z : Rest m, ∃ g, ‖g - Pi.single (Sum.inr z) 1‖ ≤ η ∧
      ∃ K, ∀ k : ℕ, ‖(Mf ε ^ k) *ᵥ g‖ ≤ K := by
    refine Filter.eventually_all.2 fun z => KreinGroups.pow_bounded_near_class hlam1 hs0 hε1 hM
      (fun ε _ _ => hform ε) (Sum.inr z) (Or.inl fun j hj => ?_) hη0
    rcases j with w | z'
    · exact absurd (hj.symm.trans (hlpair w)) (hlrest z)
    · by_cases h : z' = z
      · subst h; exact mul_self_pos.2 (hs0 _)
      · exact absurd hj (hrr z' z h)
  obtain ⟨K₀, hK₀, hev⟩ := KreinGroups.exists_class_riccati hlam1 hε1 hM
    (Equiv.refl (Fin 2 ⊕ Rest m)) (μ := 1) hlpair hlrest
  obtain ⟨C', ε₀, hε₀, hpair⟩ := network_pair hP hPr 0 hΩ hvv hvr hPQ hQP hA hPl hPr' hQl hQr
    hN1 hN2 (isCompact_singleton (x := a))
  have hc0 : coupling ((0 : Matrix n n ℝ).map (algebraMap ℝ ℂ)) v m m / 2 = 0 := by
    simp [coupling]
  have hfb : (fromBlocks 0 0 0 (-0) : Matrix (n ⊕ n) (n ⊕ n) ℝ) = 0 := by simp
  simp only [hc0, hfb] at hpair
  set c := secondHalfWidth Ω (coupling Pm v) m
  set b0 := a + secondShift Ω (coupling Pm v) m
  have hc : 0 ≤ c := Finset.sum_nonneg fun l _ => by
    have := hΩ l
    positivity
  have hcb : c ^ 2 < b0 ^ 2 := by
    rw [← sq_abs b0]; exact pow_lt_pow_left₀ hout hc two_ne_zero
  set w0 := √(b0 ^ 2 - c ^ 2) with hw0
  have hw00 : 0 < w0 := Real.sqrt_pos.2 (by linarith)
  set Y0 := ‖tongueN b0 c 0‖ + 1
  set BR := ‖(netData L Pm 0 Ω P Q m a).Nhat‖
  obtain ⟨d₀, hd₀, hd₀z⟩ := SecondOrderAveraging.exists_gap_ne hlrest
  set C3 := |C| + ‖N‖ + K₀ ^ 2 with hC3
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε₀ (lt_min hε1 one_pos)), hev, hrest,
    SecondTongue.eventually_le_of_continuous (f := fun ε => |C'| * ε) (by fun_prop) (by simp)
      one_pos,
    SecondTongue.eventually_le_of_continuous (f := fun ε => |C'| * ε +
      √((4 * (|b0| + |c| + |(0 : ℝ)|) + 2) * (|C'| * ε))) (by fun_prop) (by simp)
      (half_pos hw00),
    SecondTongue.eventually_le_of_continuous (f := fun ε => |C'| * ε) (by fun_prop) (by simp)
      (show 0 < w0 / 8 by positivity),
    SecondTongue.eventually_le_of_continuous (f := fun ε => T * ε ^ 2 * Y0) (by fun_prop)
      (by simp) (show (0 : ℝ) < 1 / 2 by norm_num),
    SecondTongue.eventually_le_of_continuous (f := fun ε => C3 * ε + T * ε ^ 2 * Y0)
      (by fun_prop) (by simp) (half_pos hd₀),
    SecondTongue.eventually_le_of_continuous (f := fun ε => T * ε ^ 2 * (BR + 1) +
      2 * (T * ε ^ 2 * Y0)) (by fun_prop) (by simp) (half_pos hd₀),
    SecondTongue.eventually_le_of_continuous (f := fun ε => K₀ * ε) (by fun_prop) (by simp) hη0]
    with ε ⟨hε0, hεε⟩ hdata hrestε hs1 hs2 hs3 hs4 hs5 hs6 hs7
  have hεε₀ : ε ≤ ε₀ := hεε.le.trans (min_le_left _ _)
  have hεε1 : ε ≤ ε1 := hεε.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε1' : ε ≤ 1 := hεε.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε2 : ε ^ 2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_left hε0.le hε1'
  obtain ⟨Z₁, Z₂, hZ₁, hZ₂, hi, hii⟩ := hpair a rfl ε hε0 hεε₀
  obtain ⟨Pb, Qb, Rb, Sb, Y, heq, hY, hYn, hQn, -⟩ := hdata
  have heq' : Mf ε = fromBlocks Pb Qb Rb Sb := by simpa using heq
  -- transport of eigenvectors
  have htoM : ∀ (μ : ℂ) (w : n ⊕ n → ℂ), w ≠ 0 → Φ ε *ᵥ w = μ • w →
      ∃ u, u ≠ 0 ∧ Mf ε *ᵥ u = μ • u := by
    intro μ w hw hμw
    refine ⟨Qe *ᵥ w, fun h0 => hw ?_, ?_⟩
    · rw [← one_mulVec w, ← hRL, ← mulVec_mulVec, h0, mulVec_zero]
    · rw [hMf, mulVec_mulVec, Matrix.mul_assoc, hRL, Matrix.mul_one, ← mulVec_mulVec, hμw,
        mulVec_smul]
  have htoΦ : ∀ (ν : ℂ) (u : Fin 2 ⊕ Rest m → ℂ), u ≠ 0 → Mf ε *ᵥ u = ν • u →
      ∃ w, w ≠ 0 ∧ Φ ε *ᵥ w = ν • w := by
    intro ν u hu hνu
    refine ⟨Pe *ᵥ u, fun h0 => hu ?_, ?_⟩
    · rw [← one_mulVec u, ← hLR, ← mulVec_mulVec, h0, mulVec_zero]
    · have e : Φ ε * Pe = Pe * Mf ε := by
        rw [hMf, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRL, Matrix.one_mul]
      rw [mulVec_mulVec, e, ← mulVec_mulVec, hνu, mulVec_smul]
  -- the roots of the pair
  obtain ⟨y₁, y₂, hroots⟩ := SecondOrderAveraging.exists_roots_two Z₁
  have hy₁ : (y₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Z₁).det = 0 := by rw [hroots]; ring
  have hy₂ : (y₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Z₁).det = 0 := by rw [hroots]; ring
  have hZ' : ‖Z₁ - tongueN b0 c 0‖ ≤ |C'| * ε :=
    hZ₁.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hε0.le)
  have hd : w0 ^ 2 = b0 ^ 2 - c ^ 2 := Real.sq_sqrt (by linarith)
  have him1 := SecondTongue.tongue_root_im_ge hZ' hs1 le_rfl hd hy₁
  have him2 := SecondTongue.tongue_root_im_ge hZ' hs1 le_rfl hd hy₂
  have htr : y₁ + y₂ = Z₁.trace := (SecondOrderAveraging.roots_two_spec hroots).1.symm
  have htrb : ‖Z₁.trace‖ ≤ 2 * (|C'| * ε) := by
    have e : Z₁.trace = (Z₁ - tongueN b0 c 0) 0 0 + (Z₁ - tongueN b0 c 0) 1 1 := by
      simp [trace_fin_two, tongueN]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith [(LTI.entry_le_opNorm (Z₁ - tongueN b0 c 0) 0 0).trans hZ',
      (LTI.entry_le_opNorm (Z₁ - tongueN b0 c 0) 1 1).trans hZ']
  have hsum : |y₁.im + y₂.im| ≤ w0 / 4 := by
    have := (abs_im_le_norm (y₁ + y₂)).trans (htr ▸ htrb)
    rw [Complex.add_im] at this
    linarith
  have hopp : y₁.im * y₂.im < 0 := by
    have hs2' : |C'| * ε + √((4 * (|b0| + |c| + |(0 : ℝ)|) + 2) * (|C'| * ε)) ≤ w0 / 2 := hs2
    have h1 : w0 / 2 ≤ |y₁.im| := le_trans (by linarith) him1
    have h2 : w0 / 2 ≤ |y₂.im| := le_trans (by linarith) him2
    rcases le_or_gt 0 y₁.im with a1 | a1 <;> rcases le_or_gt 0 y₂.im with a2 | a2
    · rw [abs_of_nonneg a1] at h1; rw [abs_of_nonneg a2] at h2
      rw [abs_of_nonneg (by linarith)] at hsum; linarith
    · rw [abs_of_nonneg a1] at h1
      exact mul_neg_of_pos_of_neg (by linarith) a2
    · rw [abs_of_nonneg a2] at h2
      exact mul_neg_of_neg_of_pos a1 (by linarith)
    · rw [abs_of_neg a1] at h1; rw [abs_of_neg a2] at h2
      rw [abs_of_neg (by linarith)] at hsum; linarith
  set τ : ℝ := T * ε ^ 2 with hτ
  have hτ0 : 0 < τ := by positivity
  have hYi : ∀ y, (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Z₁).det = 0 → ‖y‖ ≤ Y0 := fun y hy =>
    (SecondTongue.norm_le_of_det hy).trans (by
      have := norm_add_le (Z₁ - tongueN b0 c 0) (tongueN b0 c 0)
      rw [sub_add_cancel] at this
      linarith)
  have hμ1 : ∀ y, (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Z₁).det = 0 →
      ‖(1 + (τ : ℂ) * y) - 1‖ ≤ τ * Y0 := fun y hy => by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
    exact mul_le_mul_of_nonneg_left (hYi y hy) hτ0.le
  -- the eigenvalues of the rest block of `M` are far from `1`
  have hdiagE : (diagonal lam).toBlocks₂₂ = diagonal (fun z => lam (Sum.inr z)) := by
    ext z z'; simp [toBlocks₂₂, diagonal_apply]
  have hD1 : ‖(diagonal lam : Matrix (Fin 2 ⊕ Rest m) (Fin 2 ⊕ Rest m) ℂ)‖ ≤ 1 := by
    rw [linfty_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => (hlam1 x).le
  have hMD : ‖Mf ε - diagonal lam‖ ≤ (|C| + ‖N‖) * ε := by
    have e : Mf ε - diagonal lam = (Mf ε - diagonal lam * (1 + (ε : ℂ) • N)) +
        diagonal lam * ((ε : ℂ) • N) := by rw [Matrix.mul_add, Matrix.mul_one]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖diagonal lam * ((ε : ℂ) • N)‖ ≤ ε * ‖N‖ := by
      refine (norm_mul_le _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
      exact mul_le_of_le_one_left (by positivity) hD1
    have h2 := hM ε hε0 hεε1
    have h3 : C * ε ^ 2 ≤ |C| * ε :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ε)).trans
        (mul_le_mul_of_nonneg_left hε2 (abs_nonneg C))
    have h5 : (|C| + ‖N‖) * ε = |C| * ε + ε * ‖N‖ := by ring
    linarith only [h1, h2, h3, h5]
  have hSb : (Mf ε).toBlocks₂₂ = Sb := by rw [heq', toBlocks_fromBlocks₂₂]
  have hS : ∀ ν, (∃ u : Rest m → ℂ, u ≠ 0 ∧ (Sb - Y * Qb) *ᵥ u = ν • u) →
      ∀ y, (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Z₁).det = 0 → ν ≠ 1 + (τ : ℂ) * y := by
    rintro ν ⟨u, hu, hSu⟩ y hy rfl
    obtain ⟨z, hz⟩ := exists_near_diagonal (fun z => lam (Sum.inr z)) hu hSu
    have h1 : ‖Sb - Y * Qb - diagonal (fun z => lam (Sum.inr z))‖ ≤ C3 * ε := by
      have e : Sb - Y * Qb - diagonal (fun z => lam (Sum.inr z)) =
          (Mf ε - diagonal lam).toBlocks₂₂ - Y * Qb := by
        rw [← hSb, ← hdiagE, sub_right_comm]
        congr 1
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have hYQ : ‖Y * Qb‖ ≤ K₀ ^ 2 * ε := by
        refine (linfty_opNorm_mul _ _).trans ?_
        calc ‖Y‖ * ‖Qb‖ ≤ (K₀ * ε) * (K₀ * ε) :=
              mul_le_mul hYn hQn (norm_nonneg _) (by positivity)
          _ = K₀ ^ 2 * ε ^ 2 := by ring
          _ ≤ K₀ ^ 2 * ε := mul_le_mul_of_nonneg_left hε2 (sq_nonneg _)
      have := (BlockAveraging.norm_toBlocks_le (Mf ε - diagonal lam)).2.2.2
      have h5 : C3 * ε = |C| * ε + ‖N‖ * ε + K₀ ^ 2 * ε := by rw [hC3]; ring
      have h6 : (|C| + ‖N‖) * ε = |C| * ε + ‖N‖ * ε := by ring
      linarith only [this, hMD, hYQ, h5, h6]
    have h2 := hd₀z z
    have h3 := hμ1 y hy
    have h4 : ‖(1 : ℂ) - lam (Sum.inr z)‖ ≤ ‖(1 + (τ : ℂ) * y) - 1‖ +
        ‖(1 + (τ : ℂ) * y) - lam (Sum.inr z)‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) (1 + (τ : ℂ) * y) (lam (Sum.inr z))
      rw [norm_sub_rev (1 : ℂ) (1 + (τ : ℂ) * y)] at this
      exact this
    linarith only [hz.trans h1, h2, h3, h4, hs5, hd₀]
  -- the reflection condition of the pair
  have hroot : ∀ y, (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Z₁).det = 0 → y = y₁ ∨ y = y₂ := by
    intro y hy
    rwa [hroots, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hy
  set μ₁ : ℂ := 1 + (τ : ℂ) * y₁ with hμ₁
  set μ₂ : ℂ := 1 + (τ : ℂ) * y₂ with hμ₂
  have hE : (fun z : Rest m => lam (Sum.inr z)) =
      fun z => cexp (((2 * Real.pi / Ω m : ℝ) : ℂ) * lN Ω z.1) :=
    funext fun z => hlamT (Sum.inr z)
  have hZ2 : ‖Z₂‖ ≤ BR + 1 := by
    have h1 := norm_add_le (Z₂ - (netData L Pm 0 Ω P Q m a).Nhat.toBlocks₂₂)
      (netData L Pm 0 Ω P Q m a).Nhat.toBlocks₂₂
    rw [sub_add_cancel] at h1
    have h2 := (BlockAveraging.norm_toBlocks_le (netData L Pm 0 Ω P Q m a).Nhat).2.2.2
    have h3 : C' * ε ≤ |C'| * ε := mul_le_mul_of_nonneg_right (le_abs_self _) hε0.le
    linarith only [h1, h2, h3, hZ₂, hs1]
  have hR : ∀ ν, (∃ v, v ≠ 0 ∧ fromBlocks Pb Qb Rb Sb *ᵥ v = ν • v) →
      (ν = (star μ₁)⁻¹ ∨ ν = (star μ₂)⁻¹) → ν = μ₁ ∨ ν = μ₂ := by
    rintro ν ⟨u, hu, hMu⟩ hν
    rw [← heq'] at hMu
    obtain ⟨w, hw, hΦw⟩ := htoΦ ν u hu hMu
    rcases hii ν w hw hΦw with ⟨y, hy, rfl⟩ | ⟨u', hu', hAu⟩
    · rcases hroot y hy with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    · exfalso
      obtain ⟨z, hz⟩ := exists_near_diagonal (fun z : Rest m => lam (Sum.inr z)) hu' hAu
      have hA : ‖(diagonal fun z : Rest m => cexp (((2 * Real.pi / Ω m : ℝ) : ℂ) * lN Ω z.1)) *
          (1 + (τ : ℂ) • Z₂) - diagonal (fun z : Rest m => lam (Sum.inr z))‖ ≤
          τ * (BR + 1) := by
        rw [hE, Matrix.mul_add, Matrix.mul_one, add_sub_cancel_left]
        refine (norm_mul_le _ _).trans ?_
        have hd : ‖(diagonal fun z : Rest m =>
            cexp (((2 * Real.pi / Ω m : ℝ) : ℂ) * lN Ω z.1))‖ ≤ 1 := by
          rw [linfty_opNorm_diagonal]
          exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun z => (norm_exp_lN Ω _ _).le
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
        calc _ ≤ 1 * (τ * ‖Z₂‖) := mul_le_mul_of_nonneg_right hd (by positivity)
          _ ≤ τ * (BR + 1) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hZ2 hτ0.le
      have hν1 : ‖ν - 1‖ ≤ 2 * (τ * Y0) := by
        rcases hν with rfl | rfl
        · have h := hμ1 y₁ hy₁
          exact (norm_star_inv_sub_one (h.trans hs4)).trans (by linarith only [h])
        · have h := hμ1 y₂ hy₂
          exact (norm_star_inv_sub_one (h.trans hs4)).trans (by linarith only [h])
      have h2 := hd₀z z
      have h4 : ‖1 - lam (Sum.inr z)‖ ≤ ‖ν - 1‖ + ‖ν - lam (Sum.inr z)‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) ν (lam (Sum.inr z))
        rwa [norm_sub_rev (1 : ℂ) ν] at this
      linarith only [hz.trans hA, h2, h4, hν1, hs6, hd₀]
  have him : μ₁.im * μ₂.im < 0 := by
    have e1 : μ₁.im = τ * y₁.im := by simp [hμ₁]
    have e2 : μ₂.im = τ * y₂.im := by simp [hμ₂]
    rw [e1, e2, show τ * y₁.im * (τ * y₂.im) = (τ * τ) * (y₁.im * y₂.im) by ring]
    exact mul_neg_of_pos_of_neg (mul_pos hτ0 hτ0) hopp
  have h1 : ∃ v, v ≠ 0 ∧ fromBlocks Pb Qb Rb Sb *ᵥ v = μ₁ • v := by
    obtain ⟨w, hw, hΦw⟩ := hi y₁ hy₁
    obtain ⟨u, hu, hMu⟩ := htoM _ w hw hΦw
    exact ⟨u, hu, heq' ▸ hMu⟩
  have h2 : ∃ v, v ≠ 0 ∧ fromBlocks Pb Qb Rb Sb *ᵥ v = μ₂ • v := by
    obtain ⟨w, hw, hΦw⟩ := hi y₂ hy₂
    obtain ⟨u, hu, hMu⟩ := htoM _ w hw hΦw
    exact ⟨u, hu, heq' ▸ hMu⟩
  have hF := hform ε
  rw [heq'] at hF
  obtain ⟨Cb, hCb⟩ := KreinGroups.pair_block_bounded hY hF hS0 h1 h2
    (fun ν hν => ⟨hS ν hν y₁ hy₁, hS ν hν y₂ hy₂⟩) hR him
  have hKb : ∀ (k : ℕ) (v : Fin 2 → ℂ), ‖(Pb + Qb * Y) ^ k *ᵥ v‖ ≤ Cb * ‖v‖ := fun k v =>
    (linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right (hCb k) (norm_nonneg _))
  have hbasis : ∀ i, ∃ g : Fin 2 ⊕ Rest m → ℂ, ‖g - Pi.single i 1‖ ≤
      1 / (2 * (Fintype.card (Fin 2 ⊕ Rest m) + 1)) ∧
      ∃ K, ∀ k : ℕ, ‖(Mf ε ^ k) *ᵥ g‖ ≤ K := by
    rintro (w | z)
    · obtain ⟨g, hg, hK⟩ := KreinGroups.graph_near_single (Equiv.refl _) heq hY hKb w
      exact ⟨g, hg.trans (hYn.trans hs7), hK⟩
    · exact hrestε z
  obtain ⟨Kp, hKp⟩ := KreinGroups.pow_bounded_of_near_basis hbasis
  refine ⟨fun μ y hy hμy => ?_, ?_⟩
  · obtain ⟨u, hu, hMu⟩ := htoM μ y hy hμy
    exact KreinGroups.norm_eq_one_of_pow_bounded (hform ε) hS0 hKp hu hMu
  · have hΦe : Φ ε = Pe * Mf ε * Qe := by
      simp only [hMf, Matrix.mul_assoc]
      rw [hRL, Matrix.mul_one, ← Matrix.mul_assoc, hRL, Matrix.one_mul]
    have hpow : ∀ k : ℕ, Φ ε ^ k = Pe * Mf ε ^ k * Qe := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hRL]
      | succ k ih =>
        rw [pow_succ, ih, pow_succ, hΦe]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Qe Pe, hLR, Matrix.one_mul]
    refine ⟨‖Pe‖ * max Kp 0 * ‖Qe‖, fun k y => ?_⟩
    show ‖(Φ ε ^ k) *ᵥ y‖ ≤ _
    rw [hpow, ← mulVec_mulVec, ← mulVec_mulVec]
    calc ‖Pe *ᵥ (Mf ε ^ k *ᵥ (Qe *ᵥ y))‖ ≤ ‖Pe‖ * ‖Mf ε ^ k *ᵥ (Qe *ᵥ y)‖ :=
          linfty_opNorm_mulVec _ _
      _ ≤ ‖Pe‖ * (max Kp 0 * ‖Qe *ᵥ y‖) := mul_le_mul_of_nonneg_left
          ((hKp k _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
          (norm_nonneg _)
      _ ≤ ‖Pe‖ * (max Kp 0 * (‖Qe‖ * ‖y‖)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (linfty_opNorm_mulVec _ _) (le_max_right _ _))
          (norm_nonneg _)
      _ = ‖Pe‖ * max Kp 0 * ‖Qe‖ * ‖y‖ := by ring

end Network

end powerlib.ParametricResonance.NetworkSecondTongue
