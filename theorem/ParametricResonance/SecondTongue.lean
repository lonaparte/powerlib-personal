import theorem.ParametricResonance.SecondOrderOrbit
import theorem.ParametricResonance.KreinGroups

/-! # The second Mathieu tongue at Floquet level

The network document says that the second tongue of a principal mode lies at `ω_p = Ω_m` and has
width `O(ε²)`. `NetworkOscillator`'s `Model boundary.` recorded three missing steps; this module
does them for one mode, the Mathieu equation `φ̈ + (Ω² + εp cos ω_p t)φ = 0` with
`ω_p = Ω + ε²a`. The order-`ε²` time scaling (`monodromy_detuned2`, `detunedRem2_bound`) turns
the pump offset into the constant `ε²` term `−(a/Ω)A₀`. In the modal coordinates `±jΩ` the
first-order slow flow vanishes (`mathieuData_Mhat`) and the second-order one is explicit
(`mathieuData_Nhat`): `S₂ = N̂ = [[−jb, −jc], [jc, jb]]`, `b = a + p²/(12Ω³)`, `c = p²/(8Ω³)`,
eigenvalues `±√(c² − b²)`. A pair lemma for roots only `ε²|ν₁ − ν₂|` apart (`pair_eig_near`)
gives the Floquet statements: unstable for `|a + p²/(12Ω³)| < a₂`, all multipliers on the unit
circle with bounded powers for `|a + p²/(12Ω³)| > a₂`, `a₂ = p²/(8Ω³)`. In `ω_p` the tongue is
`Ω − ε²p²/(12Ω³) ± ε²a₂`: width `2a₂ε²`, centre shifted by `−ε²p²/(12Ω³)`.

Model boundary.
* System: `physJ (Element.mathieuA₀ 0 Ω) 0 (Element.mathieuA₁ 1 p) 0 ω_p ε`, the state matrix
  `[[0, 1], [−(Ω² + εp cos ω_p t), 0]]` of `(φ, φ̇)` (`mathieu_physJ`), `Ω > 0`, `p` real,
  undamped: the paper's network `φ̈ + (L + εP cos ω_p t)φ = 0` with one node, `L = Ω²`, `P = p`.
  The offset `a` is fixed while `ε → 0`, and `ε₀` depends on `Ω`, `p`, `a`. Uniformity over a
  compact set of `a` (which would make "width `2a₂ε² + o(ε²)`" uniform) is not stated; it would
  follow from `SecondOrderAveraging.Data.monodromy_family` (the `ε²` coefficient depends
  continuously on `a`) with the same argument.
* Stability is the undamped, Hamiltonian kind: the monodromy is real with determinant one
  (`KreinStrongStability.transition_preserves`), a non-real multiplier forces `|tr| < 2`
  (`abs_trace_lt_two_of_nonreal`), and `KreinGroups.pow_bounded_elliptic` gives bounded powers.
  Damping of order `ε²` is not treated.
* The boundary `|a + p²/(12Ω³)| = a₂`: `N̂` has the double root `0` with a Jordan block, which
  the second-order data do not decide (`AveragingUndecided.undecided`, `k = 1`); nothing is
  claimed there.
* Generic parts. The time scaling holds for any `physJ` whose `ε²` remainder is `εR_ε` (so that
  the scaled `ε²` term is the constant `−(a/ω)A₀c`); a general `ε²` remainder would be evaluated
  at the scaled time and needs a Lipschitz estimate, not done. `pair_eig_near` is for a modal
  system whose whole state is the resonant pair (`Data` on `Fin 2`, `e^{Tλ_i} = c`, `M̂ = 0`,
  `N̂` with distinct eigenvalues). A pair inside a larger system (the other modes of a network)
  needs the reduction `SecondOrderAveraging.Data.cluster_reduce` with separation `sε²` instead
  of `sε`, and the explicit `S₂` of a network pair sums over the other modes; both are not done
  (general `n` is out of scope).

Source: "网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05) §3, the
paragraph on higher tongues ("高阶舌 …来自 n 阶平均，本文不展开"), and §4, the paragraphs after
Corollary `cor:thm1` ("二阶舌在 `ω = Ω_j`"; "高阶舌宽度为 `O(εⁿ)`"). It restates Chikmagalur &
Bamieh, arXiv:2406.11117v1, §I-B (the `n`-th Mathieu tongue has width `∼ εⁿ`), §II (second
tongue at `ω = Ω_j`) and eqs. (28)–(29).

Results.
* Order-`ε²` time scaling: `detunedRem2`, `physJ_detuned2`, `monodromy_detuned2`,
  `detunedRem2_bound`.
* Pair with vanishing first-order slow flow: `pair_eig_near`.
* The Mathieu pair: `modalL`, `modalR`, `modalLam`, `modalG`, `mathieuData`, `mathieuData_Mhat`
  (`M̂ = 0`), `mathieuData_Nhat` (the explicit `S₂`), `mathieu_physJ`.
* `2 × 2`: `abs_trace_lt_two_of_nonreal`.
* Floquet level: `mathieu_eig_near`, `mathieu_second_unstable`, `mathieu_second_stable`,
  `mathieu_second_shift`.

Corrections.
* The second tongue is not symmetric about `ω_p = Ω`: the statement "unstable for `|a| < a₂`,
  stable for `|a| > a₂`" (`ω_p = Ω + ε²a`) fails for `p ≠ 0`. At `a = a₂/2` the system is
  stable and at `a = −4a₂/3` unstable for all small `ε` (`mathieu_second_shift`). The tongue is
  `|a + p²/(12Ω³)| < a₂`; the source's "二阶舌在 `ω = Ω_j`" (`a = 0` is inside, since
  `p²/(12Ω³) < a₂`) and "宽度 `O(ε²)`" hold, with width `2a₂ε² = p²ε²/(4Ω³)`.

Family and connection conclusions.
* None: Floquet theory of the modulated linear oscillator (foundation); the paper's network
  with one node; no engineering model family.
-/

noncomputable section
namespace powerlib.ParametricResonance.SecondTongue

open Complex Matrix Filter Topology Set
open scoped Matrix.Norms.Operator
open BlockAveraging (physJ)
open TwoToOne (modReal)
open SecondOrderAveraging (Data)

section Scaling

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The `ε³` coefficient of the system pumped at `ω + ε²a` after the time scaling
`t = (ω/(ω + ε²a)) s`: `(εa²/(ω(ω + ε²a))) A₀c − (a/(ω + ε²a))(A₀' + Re{A₁ e^{jωs}}) +
(ω/(ω + ε²a)) R_ε(ωs/(ω + ε²a))`. -/
def detunedRem2 (A0c A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ)
    (ω a ε s : ℝ) : Matrix X X ℝ :=
  (ε * a ^ 2 / (ω * (ω + ε ^ 2 * a))) • A0c - (a / (ω + ε ^ 2 * a)) • (A0' + modReal A1 ω s) +
    (ω / (ω + ε ^ 2 * a)) • Rm ε (ω / (ω + ε ^ 2 * a) * s)

omit [Fintype X] [DecidableEq X] in
/-- **Order-`ε²` time scaling.** For the system pumped at `ω + ε²a` with an `ε³` remainder
`εR_ε`, the scaling `t = (ω/(ω + ε²a)) s` gives the system pumped at `ω` whose `ε²` term is the
constant `−(a/ω) A₀c` and whose remainder is `ε³ detunedRem2`. -/
@[tmio T, powerlib_foundation] theorem physJ_detuned2 (A0c A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ) {ω a ε : ℝ} (hω : ω ≠ 0)
    (hp : ω + ε ^ 2 * a ≠ 0) (s : ℝ) :
    (ω / (ω + ε ^ 2 * a)) • physJ A0c A0' A1 (fun ε t => ε • Rm ε t) (ω + ε ^ 2 * a) ε
        (ω / (ω + ε ^ 2 * a) * s) =
      physJ A0c A0' A1 (fun ε s => -(a / ω) • A0c + ε • detunedRem2 A0c A0' A1 Rm ω a ε s)
        ω ε s := by
  have hm : modReal A1 (ω + ε ^ 2 * a) (ω / (ω + ε ^ 2 * a) * s) = modReal A1 ω s :=
    CombinationDetuned.modReal_congr A1 (by field_simp)
  simp only [physJ, detunedRem2, hm]
  set M := A0' + modReal A1 ω s
  match_scalars <;> field_simp <;> ring

/-- **Time scaling of the monodromy at order `ε²`.** The monodromy of the system pumped at
`ω + ε²a` over its period equals the monodromy over `2π/ω` of the system pumped at `ω` with the
`ε²` term `−(a/ω) A₀c` and the remainder `ε³ detunedRem2` (`physJ_detuned2`,
`CombinationDetuned.transition_comp_mul`). -/
@[tmio T, powerlib_foundation] theorem monodromy_detuned2 (A0c A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ) {ω a ε : ℝ} (hω : 0 < ω)
    (hp : 0 < ω + ε ^ 2 * a) (hRc : Continuous (Rm ε)) :
    Periodic.monodromy (physJ A0c A0' A1 (fun ε t => ε • Rm ε t) (ω + ε ^ 2 * a) ε)
        (2 * Real.pi / (ω + ε ^ 2 * a)) 0 =
      Periodic.monodromy
        (physJ A0c A0' A1 (fun ε s => -(a / ω) • A0c + ε • detunedRem2 A0c A0' A1 Rm ω a ε s)
          ω ε) (2 * Real.pi / ω) 0 := by
  have e : physJ A0c A0' A1 (fun ε s => -(a / ω) • A0c + ε • detunedRem2 A0c A0' A1 Rm ω a ε s)
      ω ε = fun s => (ω / (ω + ε ^ 2 * a)) •
        physJ A0c A0' A1 (fun ε t => ε • Rm ε t) (ω + ε ^ 2 * a) ε (ω / (ω + ε ^ 2 * a) * s) :=
    funext fun s => (physJ_detuned2 A0c A0' A1 Rm hω.ne' hp.ne' s).symm
  simp only [Periodic.monodromy, zero_add]
  rw [e, CombinationDetuned.transition_comp_mul
    (CombinationDetuned.continuous_physJ A0c A0' A1 _ (hRc.const_smul ε)) _ (by positivity)]
  congr 1
  field_simp

/-- **The order-`ε²` remainder is bounded** (the analogue of
`CombinationDetuned.detunedRem_bound`): `detunedRem2` is continuous and uniformly bounded for
small `ε`, where also `ω + ε²a ≥ ω/2`. -/
@[tmio T, powerlib_foundation] theorem detunedRem2_bound (A0c A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {Rm : ℝ → ℝ → Matrix X X ℝ} {ω ε1 CR : ℝ} (hω : 0 < ω) (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) (a : ℝ) :
    ∃ ε2 C2, 0 < ε2 ∧ (∀ ε, 0 < ε → ε ≤ ε2 → ω / 2 ≤ ω + ε ^ 2 * a ∧ ε ≤ ε1 ∧ ε ≤ 1) ∧
      (∀ ε, 0 < ε → ε ≤ ε2 → Continuous (detunedRem2 A0c A0' A1 Rm ω a ε)) ∧
      (∀ ε, 0 < ε → ε ≤ ε2 → ∀ t, ‖detunedRem2 A0c A0' A1 Rm ω a ε t‖ ≤ C2) := by
  obtain ⟨M1, hM1⟩ := Periodic.exists_bound_of_periodic (TwoToOne.continuous_modReal A1 ω)
    (TwoToOne.periodic_modReal A1 hω.ne') (by positivity)
  set ε2 := min (min ε1 1) (ω / (2 * (|a| + 1))) with hε2
  have hpos : ∀ ε, 0 < ε → ε ≤ ε2 → ω / 2 ≤ ω + ε ^ 2 * a ∧ ε ≤ ε1 ∧ ε ≤ 1 := by
    intro ε hε hle
    have h1 : ε ≤ 1 := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
    refine ⟨?_, hle.trans ((min_le_left _ _).trans (min_le_left _ _)), h1⟩
    have h2 : ε * (2 * (|a| + 1)) ≤ ω := by
      have := (le_div_iff₀ (by positivity)).1 (hle.trans (min_le_right _ _))
      linarith
    have h3 : -(ε ^ 2 * |a|) ≤ ε ^ 2 * a := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le a) (sq_nonneg ε)
    have h4 : ε ^ 2 * |a| ≤ ε * |a| := by
      have : ε ^ 2 ≤ ε := by nlinarith
      exact mul_le_mul_of_nonneg_right this (abs_nonneg a)
    nlinarith [abs_nonneg a]
  refine ⟨ε2, 2 * a ^ 2 / ω ^ 2 * ‖A0c‖ + 2 * |a| / ω * (‖A0'‖ + max M1 0) + 2 * max CR 0,
    lt_min (lt_min hε1 one_pos) (by positivity), hpos, fun ε hε hle => ?_, fun ε hε hle t => ?_⟩
  · have hc := hRc ε hε (hpos ε hε hle).2.1
    have h1 : Continuous fun s => A0' + modReal A1 ω s :=
      continuous_const.add (TwoToOne.continuous_modReal A1 ω)
    have h2 : Continuous fun s => Rm ε (ω / (ω + ε ^ 2 * a) * s) :=
      hc.comp (continuous_const.mul continuous_id)
    unfold detunedRem2
    exact (continuous_const.sub (h1.const_smul (a / (ω + ε ^ 2 * a)))).add
      (h2.const_smul (ω / (ω + ε ^ 2 * a)))
  · obtain ⟨hp, hε1', hε1''⟩ := hpos ε hε hle
    have hp0 : 0 < ω + ε ^ 2 * a := by linarith
    have hM : ‖modReal A1 ω t‖ ≤ max M1 0 := (hM1 t).trans (le_max_left _ _)
    have hR : ‖Rm ε (ω / (ω + ε ^ 2 * a) * t)‖ ≤ max CR 0 :=
      (hRb ε hε hε1' _).trans (le_max_left _ _)
    have k1 : ‖ε * a ^ 2 / (ω * (ω + ε ^ 2 * a))‖ ≤ 2 * a ^ 2 / ω ^ 2 := by
      rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg a) hω.le,
        mul_nonneg (mul_nonneg (sq_nonneg a) hω.le) hω.le, mul_nonneg hε.le (sq_nonneg a)]
    have k2 : ‖a / (ω + ε ^ 2 * a)‖ ≤ 2 * |a| / ω := by
      rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hp0.le,
        div_le_div_iff₀ hp0 hω]
      nlinarith [abs_nonneg a]
    have k3 : ‖ω / (ω + ε ^ 2 * a)‖ ≤ 2 := by
      rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hp0]
      linarith
    unfold detunedRem2
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_
    · rw [norm_smul]; exact mul_le_mul_of_nonneg_right k1 (norm_nonneg _)
    · rw [norm_smul]
      exact mul_le_mul k2 ((norm_add_le _ _).trans (add_le_add le_rfl hM)) (norm_nonneg _)
        (by positivity)
    · rw [norm_smul]; exact mul_le_mul k3 hR (norm_nonneg _) (by positivity)

end Scaling

section Pair

variable {α β : Type*}

/-- **A resonant pair whose first-order slow flow vanishes.** For a modal system on two modes
(`Data` on `Fin 2`, `ω > 0`, `T = 2π/ω`) with `e^{Tλ_i} = c ≠ 0` for both modes, `M̂ = 0` and
the second-order slow-flow matrix `N̂` with distinct eigenvalues `ν₁ ≠ ν₂`: for every `η > 0`, all
small `ε > 0`, every remainder `‖R‖ ≤ C_R` and every fundamental matrix `X`, the monodromy `X(T)`
has an eigenvalue `c(1 + Tε²y)` with `|y − ν₁| < η`. The roots are only `ε²|ν₁ − ν₂|` apart:
`Data.monodromy_second` puts `C₀⁻¹X(T)C₀` within `O(ε³)` of `c(I + Tε²N̂)`, so
`(c⁻¹C₀⁻¹X(T)C₀ − I)/(Tε²)` is within `O(ε)` of `N̂` (`exists_eig_near_sep`). -/
@[tmio T, powerlib_foundation] theorem pair_eig_near (d : Data (Fin 2) α β) (hω : 0 < d.ω)
    {c : ℂ} (hc0 : c ≠ 0) (hc : ∀ i, cexp ((2 * Real.pi / d.ω : ℝ) * d.lam i) = c)
    (hM : d.Mhat = 0) {ν₁ ν₂ : ℂ}
    (hN : ∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - d.Nhat).det = (z - ν₁) * (z - ν₂))
    (hne : ν₁ ≠ ν₂) (CR : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ R : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ t ∈ Icc 0 (2 * Real.pi / d.ω), ‖R t‖ ≤ CR) → ∀ X : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      X 0 = 1 → (∀ t, HasDerivAt X (d.sys ε R t * X t) t) →
      ∃ y : ℂ, ‖y - ν₁‖ < η ∧ ∃ w : Fin 2 → ℂ, w ≠ 0 ∧
        X (2 * Real.pi / d.ω) *ᵥ w = (c * (1 + ((2 * Real.pi / d.ω * ε ^ 2 : ℝ) : ℂ) * y)) • w := by
  obtain ⟨Km, hKm⟩ := d.monodromy_second hω CR
  set T := 2 * Real.pi / d.ω with hT
  have hT0 : 0 < T := by positivity
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 = ‖d.W 0‖ + ‖d.V 0‖ + ‖d.W 0‖ * ‖d.V 0‖ := ⟨_, rfl⟩
  have hw00 : 0 ≤ w0 := by rw [hw0]; positivity
  set N := d.Nhat with hNd
  obtain ⟨C', hC'⟩ : ∃ C', C' = 2 * |Km| / (T * ‖c‖) + T / 2 * ‖N‖ ^ 2 := ⟨_, rfl⟩
  have hC'0 : 0 ≤ C' := by rw [hC']; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = ‖ν₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - N‖ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; exact norm_nonneg _
  obtain ⟨s, hs⟩ : ∃ s, s = ‖ν₁ - ν₂‖ := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = 4 * (4 * A * C' + 2 * C' ^ 2) / s := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min 1 (min (1 / (2 * w0 + 1)) (min (s / (4 * C' + 1))
      (η / (K₁ + 1)))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  filter_upwards [Ioo_mem_nhdsGT hδ0] with ε ⟨hε0, hεδ⟩ R hR X hX0 hX
  rw [hδ] at hεδ
  have hε1 : ε ≤ 1 := hεδ.le.trans (min_le_left _ _)
  have hεw : ε < 1 / (2 * w0 + 1) := hεδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεs : ε < s / (4 * C' + 1) :=
    hεδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεη : ε < η / (K₁ + 1) :=
    hεδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hm := hKm ε hε0.le hε1 R hR X hX0 hX
  -- the frame and the slow flow
  have hexp : NormedSpace.exp (T • diagonal d.lam) = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Data.exp_smul_diagonal]
    ext i j
    simp only [diagonal_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
    split_ifs with h
    · rw [h, hT, hc]; ring
    · ring
  have hslow : d.slow ε = ((ε : ℂ) ^ 2) • N := by
    rw [Data.slow, hM, smul_zero, zero_add]
  set C₀ := d.nearId ε 0 with hC₀
  have hC0h : ‖C₀ - 1‖ ≤ 1 / 2 := d.nearId_half hε0.le hε1 hw0.ge hεw
  obtain ⟨-, hinv', hinv, hinvn⟩ := SecondOrderAveraging.near_one hC0h
  set P := C₀⁻¹ * X T * C₀ with hP
  have hTe : (0 : ℝ) < T * ε ^ 2 := by positivity
  have hTe' : ((T * ε ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hTe.ne'
  set Z := ((T * ε ^ 2 : ℝ) : ℂ)⁻¹ • (c⁻¹ • P - 1) with hZ
  have hPZ : P = c • (1 + ((T * ε ^ 2 : ℝ) : ℂ) • Z) := by
    rw [hZ, smul_smul, mul_inv_cancel₀ hTe', one_smul, add_sub_cancel, smul_smul,
      mul_inv_cancel₀ hc0, one_smul]
  -- `Z` is within `C' ε` of `N̂`
  have hZN : ‖Z - N‖ ≤ C' * ε := by
    have hflow : d.flow2 ε T = 1 + ((T * ε ^ 2 : ℝ) : ℂ) • N +
        ((T : ℂ) ^ 2 / 2 * (ε : ℂ) ^ 4) • (N * N) := by
      rw [Data.flow2, hslow, smul_mul_smul_comm, smul_smul, smul_smul]
      push_cast
      congr 2
      ring
    have hD : C₀⁻¹ * (X T * C₀ - C₀ * NormedSpace.exp (T • diagonal d.lam) * d.flow2 ε T) =
        P - c • d.flow2 ε T := by
      rw [hexp, Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc, Matrix.mul_sub, Matrix.mul_smul,
        ← Matrix.mul_assoc C₀⁻¹ C₀, hinv, Matrix.one_mul, ← Matrix.mul_assoc]
    have e1 : Z - N = ((T * ε ^ 2 : ℝ) : ℂ)⁻¹ • c⁻¹ • (C₀⁻¹ * (X T * C₀ - C₀ *
        NormedSpace.exp (T • diagonal d.lam) * d.flow2 ε T)) +
        ((T : ℂ) / 2 * (ε : ℂ) ^ 2) • (N * N) := by
      rw [hD, hZ, hflow]
      have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
      have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε0.ne'
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_inv, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hTe.le]
    have h1 : ‖C₀⁻¹ * (X T * C₀ - C₀ * NormedSpace.exp (T • diagonal d.lam) * d.flow2 ε T)‖ ≤
        2 * (|Km| * ε ^ 3) :=
      (norm_mul_le _ _).trans (mul_le_mul hinvn (hm.trans (mul_le_mul_of_nonneg_right
        (le_abs_self Km) (by positivity))) (norm_nonneg _) (by norm_num))
    have h2 : ‖(T : ℂ) / 2 * (ε : ℂ) ^ 2‖ = T / 2 * ε ^ 2 := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hT0.le, Real.norm_of_nonneg hε0.le]
      norm_num
    rw [h2]
    have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc0
    have h3 : (T * ε ^ 2)⁻¹ * (‖c‖⁻¹ *
        ‖C₀⁻¹ * (X T * C₀ - C₀ * NormedSpace.exp (T • diagonal d.lam) * d.flow2 ε T)‖) ≤
        2 * |Km| / (T * ‖c‖) * ε := by
      calc _ ≤ (T * ε ^ 2)⁻¹ * (‖c‖⁻¹ * (2 * (|Km| * ε ^ 3))) := by gcongr
        _ = 2 * |Km| / (T * ‖c‖) * ε := by field_simp
    have h4 : T / 2 * ε ^ 2 * ‖N * N‖ ≤ T / 2 * ‖N‖ ^ 2 * ε := by
      have : ‖N * N‖ ≤ ‖N‖ ^ 2 := by rw [sq]; exact norm_mul_le _ _
      have hε2 : ε ^ 2 ≤ ε := pow_le_of_le_one hε0.le hε1 two_ne_zero
      calc T / 2 * ε ^ 2 * ‖N * N‖ ≤ T / 2 * ε * ‖N‖ ^ 2 := by gcongr
        _ = _ := by ring
    rw [hC', add_mul]
    exact add_le_add h3 h4
  -- an eigenvalue of `Z` near `ν₁`
  have he : ∀ i j, ‖(Z - N) i j‖ ≤ C' * ε := fun i j =>
    (LTI.entry_le_opNorm _ i j).trans hZN
  have ha : ∀ i j, ‖(ν₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - N) i j‖ ≤ A := fun i j =>
    (LTI.entry_le_opNorm _ i j).trans hA.ge
  have hse : 4 * (C' * ε) ≤ s := by
    rw [lt_div_iff₀ (by positivity)] at hεs
    have h4 : ε * (4 * C' + 1) = 4 * (C' * ε) + ε := by ring
    linarith
  obtain ⟨y, hy, hyν⟩ := SecondOrderAveraging.exists_eig_near_sep hN ha he hs0 hs.le hse
  refine ⟨y, ?_, ?_⟩
  · rw [norm_sub_rev]
    refine hyν.trans_lt ?_
    have h1 : 4 * (4 * A * (C' * ε) + 2 * (C' * ε) ^ 2) / s ≤ K₁ * ε := by
      rw [hK₁, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hs0]
      have hε2 : ε ^ 2 ≤ ε := pow_le_of_le_one hε0.le hε1 two_ne_zero
      have h3 := mul_le_mul_of_nonneg_left hε2 (sq_nonneg C')
      calc 4 * (4 * A * (C' * ε) + 2 * (C' * ε) ^ 2) =
            16 * (A * C' * ε) + 8 * (C' ^ 2 * ε ^ 2) := by ring
        _ ≤ 16 * (A * C' * ε) + 8 * (C' ^ 2 * ε) := by linarith
        _ = 4 * (4 * A * C' + 2 * C' ^ 2) * ε := by ring
    refine h1.trans_lt ?_
    rw [lt_div_iff₀ (by positivity)] at hεη
    have h4 : ε * (K₁ + 1) = K₁ * ε + ε := by ring
    linarith
  · obtain ⟨u, hu, hZu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hy
    have hZu' : Z *ᵥ u = y • u := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hZu
      exact hZu.symm
    refine ⟨C₀ *ᵥ u, fun h0 => hu ?_, ?_⟩
    · rw [← one_mulVec u, ← hinv, ← mulVec_mulVec, h0, mulVec_zero]
    · have hXP : X T * C₀ = C₀ * P := by
        rw [hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv', Matrix.one_mul]
      have hPu : P *ᵥ u = (c * (1 + ((T * ε ^ 2 : ℝ) : ℂ) * y)) • u := by
        rw [hPZ, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, hZu', smul_smul]
        ext i
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      rw [mulVec_mulVec, hXP, ← mulVec_mulVec, hPu, mulVec_smul]

end Pair


section Mathieu

open Element (mathieuA₀ mathieuA₁ mathieuEig mathieuLeft mathieuRight)
open SecondOrderAveraging (modalPump resSet secular resCoeff genCoeff)

/-- The modal rows `l(Ω)`, `l(−Ω)` of the undamped oscillator `φ̈ + Ω²φ = 0`
(`Element.mathieuLeft`). -/
def modalL (Ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := of ![mathieuLeft 0 Ω, mathieuLeft 0 (-Ω)]

/-- The modal columns `r(Ω) = (1, jΩ)`, `r(−Ω) = (1, −jΩ)` (`Element.mathieuRight`). -/
def modalR (Ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := (of ![mathieuRight 0 Ω, mathieuRight 0 (-Ω)])ᵀ

/-- The modal eigenvalues `±jΩ`. -/
def modalLam (Ω : ℝ) : Fin 2 → ℂ := ![mathieuEig 0 Ω, mathieuEig 0 (-Ω)]

/-- **The modal data of the time-scaled Mathieu system** (`modalPump`): `Λ = diag(jΩ, −jΩ)`, the
pump `Re{A₁ e^{jΩt}}` with `A₁ = Element.mathieuA₁ 1 p`, no constant first-order term, and the
constant `ε²` term `−(a/Ω) A₀` of the time scaling (`monodromy_detuned2`). -/
def mathieuData (Ω p a : ℝ) : Data (Fin 2) (Fin 3) Unit :=
  modalPump (modalL Ω) (modalR Ω) (modalLam Ω) 0 (mathieuA₁ 1 p) Ω Finset.univ (fun _ => 0)
    (fun _ => ((-(a / Ω) : ℝ) : ℂ) • (mathieuA₀ 0 Ω).map (algebraMap ℝ ℂ))

@[tmio T, powerlib_foundation] private theorem modal_LR {Ω : ℝ} (hΩ : Ω ≠ 0) :
    modalL Ω * modalR Ω = 1 ∧ modalR Ω * modalL Ω = 1 ∧
      modalL Ω * (mathieuA₀ 0 Ω).map (algebraMap ℝ ℂ) * modalR Ω = diagonal (modalLam Ω) := by
  have h : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [modalL, modalR, modalLam, mathieuLeft, mathieuRight, mathieuEig, mathieuA₀,
      Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct] <;> field_simp <;> ring_nf <;>
    simp [I_sq] <;> ring_nf

/-- The kept set of the harmonic `k` on the pair `±jΩ`: the entry `(i, j)` is resonant exactly when
`k = 0` (diagonal), `k = 2` (`(0, 1)`), `k = −2` (`(1, 0)`). -/
@[tmio T, powerlib_foundation] private theorem mem_res {Ω : ℝ} (hΩ : Ω ≠ 0) (k : ℤ)
    (i j : Fin 2) : (i, j) ∈ resSet (modalLam Ω) ((((k : ℝ) * Ω : ℝ) : ℂ) * I) ↔
      k = ![![0, 2], ![-2, 0]] i j := by
  have h : (((k : ℝ) * Ω : ℝ) : ℂ) * I - modalLam Ω i + modalLam Ω j =
      ((((k - ![![0, 2], ![-2, 0]] i j : ℤ) : ℝ) * Ω : ℝ) : ℂ) * I := by
    fin_cases i <;> fin_cases j <;> simp [modalLam, mathieuEig] <;> ring
  rw [SecondOrderAveraging.mem_resSet, h, mul_eq_zero, or_iff_left I_ne_zero, ofReal_eq_zero,
    mul_eq_zero, or_iff_left hΩ, Int.cast_eq_zero, sub_eq_zero]

/-- The modal pump `L A₁ R` of `A₁ = Element.mathieuA₁ 1 p`: rows `jp/(2Ω)`, `−jp/(2Ω)`. -/
def modalG (Ω p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  of ![![I * p / (2 * Ω), I * p / (2 * Ω)], ![-(I * p / (2 * Ω)), -(I * p / (2 * Ω))]]

@[tmio T, powerlib_foundation] private theorem mathieuData_eq {Ω : ℝ} (hΩ : Ω ≠ 0) (p a : ℝ) :
    mathieuData Ω p a = SecondOrderAveraging.pump (modalLam Ω) 0 (modalG Ω p) (modalG Ω p) Ω
      Finset.univ (fun _ => 0) (fun _ => diagonal ![-(a * I), a * I]) := by
  have h : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ
  have h1 : modalL Ω * (mathieuA₁ 1 p) * modalR Ω = modalG Ω p := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [modalL, modalR, modalG, mathieuLeft, mathieuRight, mathieuEig, mathieuA₁,
        Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  have h2 : modalL Ω * (mathieuA₁ 1 p).map (starRingEnd ℂ) * modalR Ω = modalG Ω p := by
    rw [← h1]; congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [mathieuA₁]
  have h3 : modalL Ω * (((-(a / Ω) : ℝ) : ℂ) • (mathieuA₀ 0 Ω).map (algebraMap ℝ ℂ)) *
      modalR Ω = diagonal ![-(a * I), a * I] := by
    rw [Matrix.mul_smul, Matrix.smul_mul, (modal_LR hΩ).2.2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [modalLam, mathieuEig] <;> field_simp
  simp only [mathieuData, modalPump, h1, h2, h3, Matrix.map_zero _ (map_zero _), Matrix.mul_zero,
    Matrix.zero_mul]

@[tmio T, powerlib_foundation] private theorem mem_res_freq {Ω : ℝ} (hΩ : Ω ≠ 0) {γ : Type*}
    (f : γ → ℤ) (x : γ) (i j : Fin 2) :
    (i, j) ∈ resSet (modalLam Ω) (SecondOrderAveraging.freq f Ω x) ↔
      f x = ![![0, 2], ![-2, 0]] i j :=
  mem_res hΩ (f x) i j

/-- The first-order slow flow of the pair vanishes: `M̂ = 0` (the pump harmonics `±1` are not
resonant on `±jΩ`, whose differences are `0`, `±2jΩ`). -/
@[tmio T, powerlib_foundation] theorem mathieuData_Mhat {Ω : ℝ} (hΩ : Ω ≠ 0) (p a : ℝ) :
    (mathieuData Ω p a).Mhat = 0 := by
  rw [mathieuData_eq hΩ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Data.Mhat, secular, resCoeff, SecondOrderShift.resPart, Matrix.sum_apply,
      mem_res_freq hΩ, Fin.sum_univ_three, SecondOrderAveraging.pump]

/-- **The second-order slow flow of the pair** (the explicit `S₂`):
`N̂ = [[−jb, −jc], [jc, jb]]` with `b = a + p²/(12Ω³)`, `c = p²/(8Ω³)`. The off-diagonal entries
are the harmonics `±2` of the products of the pump with the first generator, the diagonal holds the
detuning `∓ja` and the mean of those products (`SecondOrderAveraging.pump_Nhat_diag_mathieu`:
`s₂ = ∓jp²/(12Ω³)`). -/
@[tmio T, powerlib_foundation] theorem mathieuData_Nhat {Ω : ℝ} (hΩ : Ω ≠ 0) (p a : ℝ) :
    (mathieuData Ω p a).Nhat =
      !![-(I * ((a + p ^ 2 / (12 * Ω ^ 3) : ℝ) : ℂ)), -(I * ((p ^ 2 / (8 * Ω ^ 3) : ℝ) : ℂ));
        I * ((p ^ 2 / (8 * Ω ^ 3) : ℝ) : ℂ), I * ((a + p ^ 2 / (12 * Ω ^ 3) : ℝ) : ℂ)] := by
  have h : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ
  rw [mathieuData_eq hΩ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Data.Nhat, secular, resCoeff, SecondOrderShift.resPart, Matrix.sum_apply,
      of_apply, mem_res_freq hΩ, Data.idx₂, Finset.sum_disjSum, Finset.univ_product_univ,
      Fintype.sum_prod_type, Fin.sum_univ_three, Data.f₂', Data.n₂, Sum.elim_inl, Sum.elim_inr,
      SecondOrderAveraging.pump, genCoeff, SecondOrderShift.gen, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [modalG, modalLam, mathieuEig, SecondOrderAveraging.freq] <;>
    field_simp <;> ring

/-- **The Mathieu system.** `physJ (Element.mathieuA₀ 0 Ω) 0 (Element.mathieuA₁ 1 p) 0 ω ε` is the
state matrix of `φ̈ + (Ω² + εp cos ωt)φ = 0` in the state `(φ, φ̇)`. -/
@[tmio T, powerlib_foundation] theorem mathieu_physJ (Ω p ω ε t : ℝ) :
    physJ (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (fun _ _ => 0) ω ε t =
      !![0, 1; -(Ω ^ 2 + ε * p * Real.cos (ω * t)), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [physJ, mathieuA₀, mathieuA₁, modReal, NormalForm.pumpRe]
  ring

/-- The Mathieu system is Hamiltonian for `G = [[0, 1], [−1, 0]]`. -/
@[tmio T, powerlib_foundation] private theorem mathieu_hamiltonian (Ω p ω ε t : ℝ) :
    (physJ (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (fun _ _ => 0) ω ε t)ᵀ * !![0, 1; -1, 0] +
      !![0, 1; -1, 0] * physJ (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (fun _ _ => 0) ω ε t = 0 := by
  rw [mathieu_physJ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- A real `2 × 2` matrix preserving `G = [[0, 1], [−1, 0]]` has determinant one
(`MᵀGM = det M · G`). -/
@[tmio T, powerlib_foundation] private theorem det_eq_one_of_form
    {M : Matrix (Fin 2) (Fin 2) ℝ} (h : Mᵀ * !![0, 1; -1, 0] * M = !![0, 1; -1, 0]) :
    M.det = 1 := by
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  rw [det_fin_two]
  linear_combination h01

/-- **A non-real multiplier of a real `2 × 2` matrix of determinant one is elliptic:**
`μ² − tμ + 1 = 0` with real `t` and `Im μ ≠ 0` gives `t = 2 Re μ` and `|μ| = 1`, so `|t| < 2`. -/
@[tmio T, powerlib_foundation] theorem abs_trace_lt_two_of_nonreal
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) {μ : ℂ} {v : Fin 2 → ℂ} (hv : v ≠ 0)
    (hMv : M.map (algebraMap ℝ ℂ) *ᵥ v = μ • v) (him : μ.im ≠ 0) : |M.trace| < 2 := by
  have h0 : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M.map (algebraMap ℝ ℂ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, by
      rw [sub_mulVec, smul_mulVec, one_mulVec, hMv, sub_self]⟩
  rw [det_fin_two] at h0 hdet
  rw [trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, one_apply_eq,
    one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
    smul_eq_mul, mul_one, mul_zero, zero_sub, Complex.coe_algebraMap] at h0
  have hre := congrArg Complex.re h0
  have him' := congrArg Complex.im h0
  simp only [Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im,
    mul_zero, sub_zero, zero_mul, add_zero, neg_zero] at hre him'
  have ht : M 0 0 + M 1 1 = 2 * μ.re := by
    have : μ.im * (2 * μ.re - (M 0 0 + M 1 1)) = 0 := by linear_combination him'
    have := (mul_eq_zero.1 this).resolve_left him
    linarith
  have hn : μ.re ^ 2 + μ.im ^ 2 = 1 := by linear_combination -hre + hdet - μ.re * ht
  have hr : μ.re ^ 2 < 1 := by
    have : 0 < μ.im ^ 2 := by positivity
    linarith
  rw [ht, abs_mul, abs_two]
  have : |μ.re| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]; exact hr
  linarith

/-- **The pair multipliers of the detuned Mathieu system.** For `Ω > 0` and a root `ν ≠ 0` of
`ν² = c² − b²` (`b = a + p²/(12Ω³)`, `c = p²/(8Ω³)`, the eigenvalues `±ν` of `N̂`) and every
`η > 0`: for all small `ε > 0` the monodromy of `φ̈ + (Ω² + εp cos((Ω + ε²a)t))φ = 0` over
`2π/(Ω + ε²a)` has the multiplier `1 + (2π/Ω)ε²y` with `|y − ν| < η` (`monodromy_detuned2`,
`SecondOrderAveraging.physJ_modal`, `pair_eig_near`). -/
@[tmio T, powerlib_foundation] theorem mathieu_eig_near {Ω : ℝ} (hΩ : 0 < Ω) (p a : ℝ)
    {ν : ℂ} (hν : ν ^ 2 = (((p ^ 2 / (8 * Ω ^ 3)) ^ 2 - (a + p ^ 2 / (12 * Ω ^ 3)) ^ 2 : ℝ) : ℂ))
    (hν0 : ν ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℂ, ‖y - ν‖ < η ∧ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      (Periodic.monodromy (physJ (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (fun _ _ => 0)
        (Ω + ε ^ 2 * a) ε) (2 * Real.pi / (Ω + ε ^ 2 * a)) 0).map (algebraMap ℝ ℂ) *ᵥ v =
        (1 + ((2 * Real.pi / Ω * ε ^ 2 : ℝ) : ℂ) * y) • v := by
  have hΩ0 := hΩ.ne'
  have hΩc : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ0
  obtain ⟨hLR, hRL, hΛ⟩ := modal_LR hΩ0
  obtain ⟨ε2, C2, hε2, hpos, hcont, hbd⟩ := detunedRem2_bound (mathieuA₀ 0 Ω) 0
    (mathieuA₁ 1 p) (Rm := fun _ _ => 0) (CR := 0) hΩ one_pos
    (fun _ _ _ => continuous_const) (fun _ _ _ _ => by simp) a
  have hc : ∀ i, cexp ((2 * Real.pi / (mathieuData Ω p a).ω : ℝ) *
      (mathieuData Ω p a).lam i) = 1 := by
    have hl : (mathieuData Ω p a).lam = modalLam Ω := rfl
    have hw : (mathieuData Ω p a).ω = Ω := rfl
    simp only [hl, hw]
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have e : ((2 * Real.pi / Ω : ℝ) : ℂ) * modalLam Ω 0 = 2 * Real.pi * I := by
        simp [modalLam, mathieuEig]; field_simp
      rw [e, Complex.exp_two_pi_mul_I]
    · have e : ((2 * Real.pi / Ω : ℝ) : ℂ) * modalLam Ω 1 = -(2 * Real.pi * I) := by
        simp [modalLam, mathieuEig]; field_simp
      rw [e, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  have hN : ∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (mathieuData Ω p a).Nhat).det =
      (z - ν) * (z - -ν) := by
    intro z
    rw [mathieuData_Nhat hΩ0, det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
      one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
      smul_eq_mul, mul_one, mul_zero, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one]
    push_cast at hν ⊢
    linear_combination hν - ((a + p ^ 2 / (12 * Ω ^ 3)) ^ 2 - (p ^ 2 / (8 * Ω ^ 3)) ^ 2 : ℂ) * I_sq
  have hne : ν ≠ -ν := fun h => hν0 (by linear_combination h / 2)
  have H := pair_eig_near (mathieuData Ω p a) hΩ one_ne_zero hc (mathieuData_Mhat hΩ0 p a) hN hne
    (‖modalL Ω‖ * C2 * ‖modalR Ω‖) hη
  filter_upwards [H, Ioo_mem_nhdsGT hε2] with ε hH ⟨hε0, hεε⟩
  obtain ⟨hp, -, -⟩ := hpos ε hε0 hεε.le
  have hp0 : 0 < Ω + ε ^ 2 * a := by linarith
  have hm := monodromy_detuned2 (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (fun _ _ => 0) hΩ hp0
    continuous_const
  have e0 : (fun ε t => ε • (fun (_ _ : ℝ) => (0 : Matrix (Fin 2) (Fin 2) ℝ)) ε t) =
      fun _ _ => 0 := by
    funext; simp
  rw [e0] at hm
  rw [hm]
  have hRc : Continuous fun s => -(a / Ω) • mathieuA₀ 0 Ω +
      ε • detunedRem2 (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (fun _ _ => 0) Ω a ε s :=
    continuous_const.add ((hcont ε hε0 hεε.le).const_smul ε)
  obtain ⟨Y, hY0, hY, hiff⟩ := SecondOrderAveraging.physJ_modal (modalL Ω) (modalR Ω) hLR hRL hΛ
    0 (mathieuA₁ 1 p) Ω (Finset.univ : Finset Unit) (fun _ => 0)
    (fun _ => ((-(a / Ω) : ℝ) : ℂ) • (mathieuA₀ 0 Ω).map (algebraMap ℝ ℂ))
    (Rm := fun ε s => -(a / Ω) • mathieuA₀ 0 Ω +
      ε • detunedRem2 (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (fun _ _ => 0) Ω a ε s) (ε := ε) hRc
    (R₃ := fun t => (detunedRem2 (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (fun _ _ => 0) Ω a ε t).map
      (algebraMap ℝ ℂ))
    (fun t => by
      ext i j
      simp [SecondOrderAveraging.trig]) (2 * Real.pi / Ω)
  have hR : ∀ t ∈ Icc 0 (2 * Real.pi / (mathieuData Ω p a).ω), ‖modalL Ω *
      (detunedRem2 (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (fun _ _ => 0) Ω a ε t).map
        (algebraMap ℝ ℂ) * modalR Ω‖ ≤ ‖modalL Ω‖ * C2 * ‖modalR Ω‖ := fun t _ => by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (norm_nonneg _))
    rw [LTI.norm_map_algebraMap]
    exact hbd ε hε0 hεε.le t
  obtain ⟨y, hy, w, hw, hYw⟩ := hH _ hR Y hY0 hY
  obtain ⟨v, hv, hMv⟩ := (hiff _).2 ⟨w, hw, hYw⟩
  refine ⟨y, hy, v, hv, ?_⟩
  rw [hMv, one_mul]
  rfl

/-- **The second Mathieu tongue, instability.** For `φ̈ + (Ω² + εp cos ω_p t)φ = 0`, `Ω > 0`,
pumped at `ω_p = Ω + ε²a` with `|a + p²/(12Ω³)| < p²/(8Ω³)`, the system is Floquet unstable for
all small `ε > 0`: the multiplier `1 + (2π/Ω)ε²y` with `Re y` near `√(c² − b²) > 0`
(`mathieu_eig_near`). -/
@[tmio T, powerlib_foundation] theorem mathieu_second_unstable {Ω p a : ℝ} (hΩ : 0 < Ω)
    (ha : |a + p ^ 2 / (12 * Ω ^ 3)| < p ^ 2 / (8 * Ω ^ 3)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
      (physJ (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (fun _ _ => 0) (Ω + ε ^ 2 * a) ε)
      (2 * Real.pi / (Ω + ε ^ 2 * a)) := by
  set b := a + p ^ 2 / (12 * Ω ^ 3)
  set c := p ^ 2 / (8 * Ω ^ 3)
  have hd : 0 < c ^ 2 - b ^ 2 := by
    have h1 := abs_nonneg b
    nlinarith [sq_abs b]
  set r := √(c ^ 2 - b ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hd
  have hν : ((r : ℝ) : ℂ) ^ 2 = ((c ^ 2 - b ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, hr, Real.sq_sqrt hd.le]
  have hν0 : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  filter_upwards [mathieu_eig_near hΩ p a hν hν0 (half_pos hr0), self_mem_nhdsWithin]
    with ε ⟨y, hy, v, hv, hMv⟩ hε
  have hε0 : 0 < ε := hε
  have hre : r / 2 < y.re := by
    have h1 : |(y - (r : ℂ)).re| < r / 2 := (abs_re_le_norm _).trans_lt hy
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    linarith [neg_abs_le (y.re - r)]
  have hτ : 0 < 2 * Real.pi / Ω * ε ^ 2 := by positivity
  refine ⟨_, LTI.mem_spectrum_iff_exists_eigvec.2 ⟨v, hv, hMv⟩, ?_⟩
  refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
  have : 0 < (2 * Real.pi / Ω * ε ^ 2) * y.re := mul_pos hτ (by linarith)
  linarith

/-- **The second Mathieu tongue, stability.** For `φ̈ + (Ω² + εp cos ω_p t)φ = 0`, `Ω > 0`,
pumped at `ω_p = Ω + ε²a` with `|a + p²/(12Ω³)| > p²/(8Ω³)`, for all small `ε > 0` every
Floquet multiplier lies on the unit circle and the powers of the monodromy are bounded. A
multiplier `1 + (2π/Ω)ε²y` with `Im y` near `√(b² − c²) > 0` is not real
(`mathieu_eig_near`); the monodromy is real with determinant one (Hamiltonian,
`KreinStrongStability.transition_preserves`), so its trace is in `(−2, 2)`
(`abs_trace_lt_two_of_nonreal`, `KreinGroups.pow_bounded_elliptic`,
`KreinGroups.norm_eq_one_of_pow_bounded`). -/
@[tmio T, powerlib_foundation] theorem mathieu_second_stable {Ω p a : ℝ} (hΩ : 0 < Ω)
    (ha : p ^ 2 / (8 * Ω ^ 3) < |a + p ^ 2 / (12 * Ω ^ 3)|) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ (μ : ℂ) (y : Fin 2 → ℂ), y ≠ 0 → (Periodic.monodromy (physJ (mathieuA₀ 0 Ω) 0
          (mathieuA₁ 1 p) (fun _ _ => 0) (Ω + ε ^ 2 * a) ε)
          (2 * Real.pi / (Ω + ε ^ 2 * a)) 0).map (algebraMap ℝ ℂ) *ᵥ y = μ • y → ‖μ‖ = 1) ∧
      ∃ K, ∀ (k : ℕ) (y : Fin 2 → ℂ), ‖((Periodic.monodromy (physJ (mathieuA₀ 0 Ω) 0
          (mathieuA₁ 1 p) (fun _ _ => 0) (Ω + ε ^ 2 * a) ε)
          (2 * Real.pi / (Ω + ε ^ 2 * a)) 0).map (algebraMap ℝ ℂ) ^ k) *ᵥ y‖ ≤ K * ‖y‖ := by
  set b := a + p ^ 2 / (12 * Ω ^ 3)
  set c := p ^ 2 / (8 * Ω ^ 3)
  have hc0 : 0 ≤ c := by positivity
  have hd : 0 < b ^ 2 - c ^ 2 := by
    nlinarith [sq_abs b, abs_nonneg b]
  set r := √(b ^ 2 - c ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hd
  have hν : (I * (r : ℂ)) ^ 2 = ((c ^ 2 - b ^ 2 : ℝ) : ℂ) := by
    have h1 : ((r : ℝ) : ℂ) ^ 2 = ((b ^ 2 - c ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, hr, Real.sq_sqrt hd.le]
    rw [mul_pow, I_sq, h1]
    push_cast; ring
  have hν0 : I * (r : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hr0.ne')
  filter_upwards [mathieu_eig_near hΩ p a hν hν0 (half_pos hr0), self_mem_nhdsWithin]
    with ε ⟨y, hy, v, hv, hMv⟩ hε
  have hε0 : 0 < ε := hε
  set A := physJ (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (fun _ _ => 0) (Ω + ε ^ 2 * a) ε with hA
  set T := 2 * Real.pi / (Ω + ε ^ 2 * a)
  have hAc : Continuous A :=
    CombinationDetuned.continuous_physJ _ _ _ _ (Rm := fun _ _ => 0) continuous_const
  have hH : ∀ t, (A t)ᵀ * !![0, 1; -1, 0] + !![0, 1; -1, 0] * A t = 0 :=
    fun t => mathieu_hamiltonian Ω p _ ε t
  set Mo := Periodic.monodromy A T 0 with hMo
  have hdet : Mo.det = 1 := by
    apply det_eq_one_of_form
    have := KreinStrongStability.transition_preserves hAc hH (0 + T) 0
    simpa [hMo, Periodic.monodromy] using this
  have him : (1 + ((2 * Real.pi / Ω * ε ^ 2 : ℝ) : ℂ) * y).im ≠ 0 := by
    have h1 : |(y - I * (r : ℂ)).im| < r / 2 := (abs_im_le_norm _).trans_lt hy
    rw [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im] at h1
    have h2 : r / 2 < y.im := by
      simp only [zero_mul, one_mul, zero_add] at h1
      linarith [neg_abs_le (y.im - r)]
    rw [Complex.add_im, Complex.one_im, zero_add, Complex.im_ofReal_mul]
    have hτ : 0 < 2 * Real.pi / Ω * ε ^ 2 := by positivity
    exact (mul_pos hτ (by linarith)).ne'
  have htr := abs_trace_lt_two_of_nonreal hdet hv hMv him
  set g : Matrix (Fin 2) (Fin 2) ℂ := (-I) • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).map
    (algebraMap ℝ ℂ) with hg
  have hb : (Mo.map (algebraMap ℝ ℂ))ᴴ * g * Mo.map (algebraMap ℝ ℂ) = g :=
    KreinStrongStability.monodromy_preserves hAc hH T
  have hg0 : g.det ≠ 0 := by
    rw [hg, det_fin_two]
    simp
  have htrc : ‖(Mo.map (algebraMap ℝ ℂ)).trace‖ < 2 := by
    rw [show (Mo.map (algebraMap ℝ ℂ)).trace = ((Mo.trace : ℝ) : ℂ) by
      simp [Matrix.trace_fin_two]]
    rwa [Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨C, hC⟩ := KreinGroups.pow_bounded_elliptic hb hg0 htrc
  have hK : ∀ (k : ℕ) (y : Fin 2 → ℂ), ‖((Mo.map (algebraMap ℝ ℂ)) ^ k) *ᵥ y‖ ≤ C * ‖y‖ :=
    fun k y => (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _))
  exact ⟨fun μ w hw hμw => KreinGroups.norm_eq_one_of_pow_bounded hb hg0 hK hw hμw, C, hK⟩

/-- **The second tongue is not centred at `ω_p = Ω`** (correction to "unstable iff `|a| < a₂`",
`a₂ = p²/(8Ω³)`). For `p ≠ 0`: at `a = a₂/2` (`|a| < a₂`) every multiplier lies on the unit
circle with bounded powers for all small `ε`, and at `a = −4a₂/3` (`|a| > a₂`) the system is
Floquet unstable for all small `ε`. The tongue is `|a + p²/(12Ω³)| < a₂`, centred at
`ω_p = Ω − ε²p²/(12Ω³)`; its width `2a₂ε²` is as stated. -/
@[tmio T, powerlib_foundation] theorem mathieu_second_shift {Ω p : ℝ} (hΩ : 0 < Ω) (hp : p ≠ 0) :
    |p ^ 2 / (16 * Ω ^ 3)| < p ^ 2 / (8 * Ω ^ 3) ∧
    (∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ (μ : ℂ) (y : Fin 2 → ℂ), y ≠ 0 → (Periodic.monodromy (physJ (mathieuA₀ 0 Ω) 0
          (mathieuA₁ 1 p) (fun _ _ => 0) (Ω + ε ^ 2 * (p ^ 2 / (16 * Ω ^ 3))) ε)
          (2 * Real.pi / (Ω + ε ^ 2 * (p ^ 2 / (16 * Ω ^ 3)))) 0).map (algebraMap ℝ ℂ) *ᵥ y =
            μ • y → ‖μ‖ = 1) ∧
      ∃ K, ∀ (k : ℕ) (y : Fin 2 → ℂ), ‖((Periodic.monodromy (physJ (mathieuA₀ 0 Ω) 0
          (mathieuA₁ 1 p) (fun _ _ => 0) (Ω + ε ^ 2 * (p ^ 2 / (16 * Ω ^ 3))) ε)
          (2 * Real.pi / (Ω + ε ^ 2 * (p ^ 2 / (16 * Ω ^ 3)))) 0).map (algebraMap ℝ ℂ) ^ k) *ᵥ
            y‖ ≤ K * ‖y‖) ∧
    p ^ 2 / (8 * Ω ^ 3) < |-(p ^ 2 / (6 * Ω ^ 3))| ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
      (physJ (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (fun _ _ => 0)
        (Ω + ε ^ 2 * -(p ^ 2 / (6 * Ω ^ 3))) ε)
      (2 * Real.pi / (Ω + ε ^ 2 * -(p ^ 2 / (6 * Ω ^ 3)))) := by
  have hq : 0 < p ^ 2 / Ω ^ 3 := by positivity
  have e1 : p ^ 2 / (16 * Ω ^ 3) = p ^ 2 / Ω ^ 3 / 16 := by ring
  have e2 : p ^ 2 / (8 * Ω ^ 3) = p ^ 2 / Ω ^ 3 / 8 := by ring
  have e3 : p ^ 2 / (12 * Ω ^ 3) = p ^ 2 / Ω ^ 3 / 12 := by ring
  have e4 : p ^ 2 / (6 * Ω ^ 3) = p ^ 2 / Ω ^ 3 / 6 := by ring
  refine ⟨?_, mathieu_second_stable hΩ ?_, ?_, mathieu_second_unstable hΩ ?_⟩
  · rw [e1, e2, abs_of_pos (by positivity)]; linarith
  · rw [e1, e2, e3, abs_of_pos (by positivity)]; linarith
  · rw [e2, e4, abs_neg, abs_of_pos (by positivity)]; linarith
  · rw [e2, e3, e4, show -(p ^ 2 / Ω ^ 3 / 6) + p ^ 2 / Ω ^ 3 / 12 = -(p ^ 2 / Ω ^ 3 / 12) by
      ring, abs_neg, abs_of_pos (by positivity)]
    linarith

end Mathieu

end powerlib.ParametricResonance.SecondTongue
