import theorem.ParametricResonance.SecondOrderOrbit
import theorem.ParametricResonance.KreinGroups

/-! # The second Mathieu tongue at Floquet level

The network document says that the second tongue of a principal mode lies at `ω_p = Ω_m` and has
width `O(ε²)`. `NetworkOscillator`'s `Model boundary.` recorded three missing steps; this module
does them for one mode, the damped Mathieu equation
`φ̈ + 2ε²σ̂φ̇ + (Ω² + εp cos ω_p t)φ = 0` with `ω_p = Ω + ε²a`, uniformly over compact sets of
`(a, σ̂)`. The order-`ε²` time scaling (`monodromy_detuned2`, `detunedRem2_bound`) turns the pump
offset into the constant `ε²` term `−(a/Ω)A₀`. In the modal coordinates `±jΩ` the first-order slow
flow vanishes (`mathieuData_Mhat`) and the second-order one is explicit (`mathieuData_Nhat`):
`S₂ = N̂ = tongueN b c σ̂ = [[−jb − σ̂, −jc], [jc, jb − σ̂]]`, `b = a + p²/(12Ω³)`,
`c = a₂ = p²/(8Ω³)`, eigenvalues `−σ̂ ± √(c² − b²)`. A pair lemma for roots only `O(ε²)` apart,
uniform over a compact family (`pair_family`), describes the monodromy exactly by a `2 × 2`
matrix `Z` within `O(ε)` of `N̂`; elementary `2 × 2` root bounds (`tongue_root_unstable`,
`tongue_root_re_le`, `tongue_root_im_ge`) give the Floquet statements with one threshold `ε₀`
for a whole compact set: unstable for `b² + σ̂² < a₂²` (`mathieu_tongue_unstable`), all
multipliers inside the unit circle for `σ̂ > 0`, `a₂² < b² + σ̂²` (`mathieu_tongue_damped`), and,
undamped, all multipliers on the unit circle with bounded powers for `|b| > a₂`
(`mathieu_tongue_elliptic`). In `ω_p` the tongue is `Ω − ε²p²/(12Ω³) ± ε²√(a₂² − σ̂²)`.

Model boundary.
* System: `physJ (Element.mathieuA₀ 0 Ω) 0 (Element.mathieuA₁ 1 p) (σ̂ diag(0, −2)) ω_p ε`, the
  state matrix `[[0, 1], [−(Ω² + εp cos ω_p t), −2ε²σ̂]]` of `(φ, φ̇)` (`mathieu_physJ`), `Ω > 0`,
  `p` real: the paper's network `φ̈ + Dφ̇ + (L + εP cos ω_p t)φ = 0` with one node, `L = Ω²`,
  `P = p`, `D = 2ε²σ̂` (damping of the order of the second tongue; damping of order one or `ε`
  closes the tongue and is `KreinGroupsDamped`). The pointwise statements (`σ̂ = 0`:
  `mathieu_second_unstable`, `mathieu_second_stable`; `σ̂ > 0`: `mathieu_damped_tongue`) are the
  uniform ones with a one-point `K`.
* Uniformity: `ε₀` depends on `Ω`, `p` and the compact set `K` of `(a, σ̂)` (of `a` in the
  undamped stable case), which has to stay away from the boundary `b² + σ̂² = a₂²` (respectively
  `|b| = a₂`); the width "`2a₂ε² + o(ε²)`" is uniform in that sense.
* Undamped stability is the Hamiltonian kind: the monodromy is real with determinant one
  (`KreinStrongStability.transition_preserves`), a non-real multiplier forces `|tr| < 2`
  (`abs_trace_lt_two_of_nonreal`), and `KreinGroups.pow_bounded_elliptic` gives bounded powers.
  Damped stability is `|μ| < 1` for every multiplier (asymptotic stability).
* The boundaries `b² + σ̂² = a₂²` and (undamped) `|b| = a₂`: `N̂` has a double root, which the
  second-order data do not decide (`AveragingUndecided.undecided`, `k = 1`); nothing is claimed
  there.
* Generic parts. The time scaling holds for any `physJ` whose `ε²` remainder is a constant `D` plus
  `εR_ε` (so that the scaled `ε²` term is the constant `D − (a/ω)A₀c`); a general time-dependent
  `ε²` remainder would be evaluated at the scaled time and needs a Lipschitz estimate, not done.
  `pair_family` is for a modal system whose whole state is the resonant pair (`Data` on `Fin 2`,
  `e^{Tλ_i} = c`, `M̂ = 0`); a pair inside a network is `NetworkSecondTongue`.

Source: "网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05) §3, the
paragraph on higher tongues ("高阶舌 …来自 n 阶平均，本文不展开"), and §4, the paragraphs after
Corollary `cor:thm1` ("二阶舌在 `ω = Ω_j`"; "高阶舌宽度为 `O(εⁿ)`"). It restates Chikmagalur &
Bamieh, arXiv:2406.11117v1, §I-B (the `n`-th Mathieu tongue has width `∼ εⁿ`), §II (second
tongue at `ω = Ω_j`) and eqs. (28)–(29).

Results.
* Order-`ε²` time scaling: `detunedRem2`, `physJ_detuned2`, `monodromy_detuned2`,
  `detunedRem2_bound` (uniform in the offset and the constant `ε²` term).
* Pair with vanishing first-order slow flow, uniformly over a compact family: `pair_family`.
* `2 × 2` second-order slow flows of a pair: `tongueN`, `continuous_tongueN`, `norm_le_of_det`,
  `tongue_root_unstable`, `tongue_root_re_le`, `tongue_root_im_ge`; multipliers:
  `norm_one_add_lt_one`, `abs_trace_lt_two_of_nonreal`; `eventually_le_of_continuous`.
* The Mathieu pair: `modalL`, `modalR`, `modalLam`, `modalG`, `mathieuData`, `mathieuData_Mhat`
  (`M̂ = 0`), `mathieuData_Nhat` (the explicit `S₂`), `mathieu_physJ`, `mathieu_pair` (the
  monodromy through `Z`, uniformly).
* Floquet level, uniform over compact sets: `mathieu_tongue_unstable`, `mathieu_tongue_damped`,
  `mathieu_tongue_elliptic`; pointwise: `mathieu_second_unstable`, `mathieu_second_stable`,
  `mathieu_damped_tongue`, `mathieu_second_shift`.

Corrections.
* The second tongue is not symmetric about `ω_p = Ω`: the statement "unstable for `|a| < a₂`,
  stable for `|a| > a₂`" (`ω_p = Ω + ε²a`) fails for `p ≠ 0`. At `a = a₂/2` the system is
  stable and at `a = −4a₂/3` unstable for all small `ε` (`mathieu_second_shift`). The tongue is
  `|a + p²/(12Ω³)| < a₂`; the source's "二阶舌在 `ω = Ω_j`" (`a = 0` is inside, since
  `p²/(12Ω³) < a₂`) and "宽度 `O(ε²)`" hold, with width `2a₂ε² = p²ε²/(4Ω³)`.
* With damping `2ε²σ̂φ̇` the tongue is `|a + p²/(12Ω³)| < √(a₂² − σ̂²)` (as expected), about the
  same shifted centre; it closes at `σ̂ = a₂` (`mathieu_damped_tongue`).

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

/-- The `ε³` coefficient of the system pumped at `ω + ε²a`, with a constant `ε²` term `D`, after
the time scaling `t = (ω/(ω + ε²a)) s`: `(εa²/(ω(ω + ε²a))) A₀c − (a/(ω + ε²a))(A₀' +
Re{A₁ e^{jωs}}) − (εa/(ω + ε²a)) D + (ω/(ω + ε²a)) R_ε(ωs/(ω + ε²a))`. -/
def detunedRem2 (A0c A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ) (D : Matrix X X ℝ)
    (Rm : ℝ → ℝ → Matrix X X ℝ) (ω a ε s : ℝ) : Matrix X X ℝ :=
  (ε * a ^ 2 / (ω * (ω + ε ^ 2 * a))) • A0c - (a / (ω + ε ^ 2 * a)) • (A0' + modReal A1 ω s) -
    (ε * a / (ω + ε ^ 2 * a)) • D + (ω / (ω + ε ^ 2 * a)) • Rm ε (ω / (ω + ε ^ 2 * a) * s)

omit [Fintype X] [DecidableEq X] in
/-- **Order-`ε²` time scaling.** For the system pumped at `ω + ε²a` whose `ε²` term is a constant
`D` plus an `ε³` remainder `εR_ε`, the scaling `t = (ω/(ω + ε²a)) s` gives the system pumped at
`ω` whose `ε²` term is the constant `D − (a/ω) A₀c` and whose remainder is `ε³ detunedRem2`. -/
@[tmio T, powerlib_foundation] theorem physJ_detuned2 (A0c A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (D : Matrix X X ℝ) (Rm : ℝ → ℝ → Matrix X X ℝ) {ω a ε : ℝ} (hω : ω ≠ 0)
    (hp : ω + ε ^ 2 * a ≠ 0) (s : ℝ) :
    (ω / (ω + ε ^ 2 * a)) • physJ A0c A0' A1 (fun ε t => D + ε • Rm ε t) (ω + ε ^ 2 * a) ε
        (ω / (ω + ε ^ 2 * a) * s) =
      physJ A0c A0' A1
        (fun ε s => D - (a / ω) • A0c + ε • detunedRem2 A0c A0' A1 D Rm ω a ε s) ω ε s := by
  have hm : modReal A1 (ω + ε ^ 2 * a) (ω / (ω + ε ^ 2 * a) * s) = modReal A1 ω s :=
    CombinationDetuned.modReal_congr A1 (by field_simp)
  simp only [physJ, detunedRem2, hm]
  set M := A0' + modReal A1 ω s
  match_scalars <;> field_simp <;> ring

/-- **Time scaling of the monodromy at order `ε²`.** The monodromy of the system pumped at
`ω + ε²a` over its period equals the monodromy over `2π/ω` of the system pumped at `ω` with the
`ε²` term `D − (a/ω) A₀c` and the remainder `ε³ detunedRem2` (`physJ_detuned2`,
`CombinationDetuned.transition_comp_mul`). -/
@[tmio T, powerlib_foundation] theorem monodromy_detuned2 (A0c A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (D : Matrix X X ℝ) (Rm : ℝ → ℝ → Matrix X X ℝ) {ω a ε : ℝ} (hω : 0 < ω)
    (hp : 0 < ω + ε ^ 2 * a) (hRc : Continuous (Rm ε)) :
    Periodic.monodromy (physJ A0c A0' A1 (fun ε t => D + ε • Rm ε t) (ω + ε ^ 2 * a) ε)
        (2 * Real.pi / (ω + ε ^ 2 * a)) 0 =
      Periodic.monodromy (physJ A0c A0' A1
        (fun ε s => D - (a / ω) • A0c + ε • detunedRem2 A0c A0' A1 D Rm ω a ε s) ω ε)
        (2 * Real.pi / ω) 0 := by
  have e : physJ A0c A0' A1
      (fun ε s => D - (a / ω) • A0c + ε • detunedRem2 A0c A0' A1 D Rm ω a ε s) ω ε =
      fun s => (ω / (ω + ε ^ 2 * a)) • physJ A0c A0' A1 (fun ε t => D + ε • Rm ε t)
        (ω + ε ^ 2 * a) ε (ω / (ω + ε ^ 2 * a) * s) :=
    funext fun s => (physJ_detuned2 A0c A0' A1 D Rm hω.ne' hp.ne' s).symm
  simp only [Periodic.monodromy, zero_add]
  rw [e, CombinationDetuned.transition_comp_mul
    (CombinationDetuned.continuous_physJ A0c A0' A1 _
      (continuous_const.add (hRc.const_smul ε))) _ (by positivity)]
  congr 1
  field_simp

/-- **The order-`ε²` remainder is bounded, uniformly in the offset and the `ε²` term** (the
analogue of `CombinationDetuned.detunedRem_bound`): for `|a| ≤ A` and `‖D‖ ≤ B_D`,
`detunedRem2` is continuous and bounded by one constant for small `ε`, where also
`ω + ε²a ≥ ω/2`. -/
@[tmio T, powerlib_foundation] theorem detunedRem2_bound (A0c A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) {Rm : ℝ → ℝ → Matrix X X ℝ} {ω ε1 CR : ℝ}
    (hω : 0 < ω) (hε1 : 0 < ε1) (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR) (A BD : ℝ) :
    ∃ ε2 C2, 0 < ε2 ∧ ∀ a, |a| ≤ A →
      (∀ ε, 0 < ε → ε ≤ ε2 → ω / 2 ≤ ω + ε ^ 2 * a ∧ ε ≤ ε1 ∧ ε ≤ 1) ∧
      (∀ D ε, 0 < ε → ε ≤ ε2 → Continuous (detunedRem2 A0c A0' A1 D Rm ω a ε)) ∧
      (∀ D, ‖D‖ ≤ BD → ∀ ε, 0 < ε → ε ≤ ε2 → ∀ t,
        ‖detunedRem2 A0c A0' A1 D Rm ω a ε t‖ ≤ C2) := by
  obtain ⟨M1, hM1⟩ := Periodic.exists_bound_of_periodic (TwoToOne.continuous_modReal A1 ω)
    (TwoToOne.periodic_modReal A1 hω.ne') (by positivity)
  set ε2 := min (min ε1 1) (ω / (2 * (|A| + 1))) with hε2
  refine ⟨ε2, 2 * A ^ 2 / ω ^ 2 * ‖A0c‖ + 2 * |A| / ω * (‖A0'‖ + max M1 0) +
    2 * |A| / ω * BD + 2 * max CR 0, lt_min (lt_min hε1 one_pos) (by positivity), fun a ha => ?_⟩
  have haA : |a| ≤ |A| := ha.trans (le_abs_self A)
  have ha2 : a ^ 2 ≤ A ^ 2 := by
    rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hpos : ∀ ε, 0 < ε → ε ≤ ε2 → ω / 2 ≤ ω + ε ^ 2 * a ∧ ε ≤ ε1 ∧ ε ≤ 1 := by
    intro ε hε hle
    have h1 : ε ≤ 1 := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
    refine ⟨?_, hle.trans ((min_le_left _ _).trans (min_le_left _ _)), h1⟩
    have h2 : ε * (2 * (|A| + 1)) ≤ ω := by
      have := (le_div_iff₀ (by positivity)).1 (hle.trans (min_le_right _ _))
      linarith
    have h3 : -(ε ^ 2 * |a|) ≤ ε ^ 2 * a := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le a) (sq_nonneg ε)
    have h4 : ε ^ 2 * |a| ≤ ε * |A| := by
      have : ε ^ 2 ≤ ε := by nlinarith
      exact mul_le_mul this haA (abs_nonneg a) hε.le
    nlinarith [abs_nonneg A]
  refine ⟨hpos, fun D ε hε hle => ?_, fun D hD ε hε hle t => ?_⟩
  · have hc := hRc ε hε (hpos ε hε hle).2.1
    have h1 : Continuous fun s => A0' + modReal A1 ω s :=
      continuous_const.add (TwoToOne.continuous_modReal A1 ω)
    have h2 : Continuous fun s => Rm ε (ω / (ω + ε ^ 2 * a) * s) :=
      hc.comp (continuous_const.mul continuous_id)
    unfold detunedRem2
    exact ((continuous_const.sub (h1.const_smul (a / (ω + ε ^ 2 * a)))).sub
      continuous_const).add (h2.const_smul (ω / (ω + ε ^ 2 * a)))
  · obtain ⟨hp, hε1', hε1''⟩ := hpos ε hε hle
    have hp0 : 0 < ω + ε ^ 2 * a := by linarith
    have hM : ‖modReal A1 ω t‖ ≤ max M1 0 := (hM1 t).trans (le_max_left _ _)
    have hR : ‖Rm ε (ω / (ω + ε ^ 2 * a) * t)‖ ≤ max CR 0 :=
      (hRb ε hε hε1' _).trans (le_max_left _ _)
    have k1 : ‖ε * a ^ 2 / (ω * (ω + ε ^ 2 * a))‖ ≤ 2 * A ^ 2 / ω ^ 2 := by
      rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have e1 : ε * a ^ 2 ≤ A ^ 2 := by nlinarith [sq_nonneg a]
      have e2 : ω * (ω / 2) ≤ ω * (ω + ε ^ 2 * a) := mul_le_mul_of_nonneg_left hp hω.le
      nlinarith [mul_le_mul_of_nonneg_right e1 (sq_nonneg ω),
        mul_le_mul_of_nonneg_left e2 (sq_nonneg A)]
    have k2 : ‖a / (ω + ε ^ 2 * a)‖ ≤ 2 * |A| / ω := by
      rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hp0.le,
        div_le_div_iff₀ hp0 hω]
      nlinarith [abs_nonneg a]
    have kD : ‖ε * a / (ω + ε ^ 2 * a)‖ ≤ 2 * |A| / ω := by
      rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hp0.le,
        div_le_div_iff₀ hp0 hω, abs_mul, abs_of_pos hε]
      nlinarith [abs_nonneg a, mul_le_mul_of_nonneg_right hε1'' (abs_nonneg a)]
    have k3 : ‖ω / (ω + ε ^ 2 * a)‖ ≤ 2 := by
      rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hp0]
      linarith
    unfold detunedRem2
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ?_ ?_)) ?_)) ?_
    · rw [norm_smul]; exact mul_le_mul_of_nonneg_right k1 (norm_nonneg _)
    · rw [norm_smul]
      exact mul_le_mul k2 ((norm_add_le _ _).trans (add_le_add le_rfl hM)) (norm_nonneg _)
        (by positivity)
    · rw [norm_smul]; exact mul_le_mul kD hD (norm_nonneg _) (by positivity)
    · rw [norm_smul]; exact mul_le_mul k3 hR (norm_nonneg _) (by positivity)

end Scaling

section Pair

variable {α β : Type*}

/-- **A resonant pair whose first-order slow flow vanishes, uniformly over a compact family.**
For a modal system on two modes (`Data` on `Fin 2`, `ω > 0`, `T = 2π/ω`) with `e^{Tλ_i} = c ≠ 0`
for both modes and `M̂ = 0`, let the second-order coefficients `n_b(p)` depend continuously on a
parameter `p` (`withN`) and let `S` be compact. There are `C'` and `ε₀ > 0` such that for
`p ∈ S`, `0 < ε ≤ ε₀`, every remainder `‖R‖ ≤ C_R` and every fundamental matrix `X`, some
`Z` with `‖Z − N̂_p‖ ≤ C'ε` describes the monodromy exactly: the eigenvalues of `X(T)` are the
numbers `c(1 + Tε²y)` with `det(y − Z) = 0`. `Data.monodromy_family` puts `C₀⁻¹X(T)C₀`
within `O(ε³)` of `c(I + Tε²N̂_p)`, and `Z = (c⁻¹C₀⁻¹X(T)C₀ − I)/(Tε²)`. -/
@[tmio T, powerlib_foundation] theorem pair_family (d : Data (Fin 2) α β) (hω : 0 < d.ω)
    {c : ℂ} (hc0 : c ≠ 0) (hc : ∀ i, cexp ((2 * Real.pi / d.ω : ℝ) * d.lam i) = c)
    (hM : d.Mhat = 0) {P : Type*} [TopologicalSpace P] {n : P → β → Matrix (Fin 2) (Fin 2) ℂ}
    (hn : ∀ b ∈ d.K₂, Continuous fun p => n p b) {S : Set P} (hS : IsCompact S) (CR : ℝ) :
    ∃ C' ε₀ : ℝ, 0 < ε₀ ∧ ∀ p ∈ S, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ R : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ t ∈ Icc 0 (2 * Real.pi / d.ω), ‖R t‖ ≤ CR) → ∀ X : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      X 0 = 1 → (∀ t, HasDerivAt X ((d.withN (n p)).sys ε R t * X t) t) →
      ∃ Z : Matrix (Fin 2) (Fin 2) ℂ, ‖Z - (d.withN (n p)).Nhat‖ ≤ C' * ε ∧
        (∀ y : ℂ, (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Z).det = 0 → ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
          X (2 * Real.pi / d.ω) *ᵥ v = (c * (1 + ((2 * Real.pi / d.ω * ε ^ 2 : ℝ) : ℂ) * y)) • v) ∧
        ∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 → X (2 * Real.pi / d.ω) *ᵥ v = μ • v →
          ∃ y : ℂ, (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Z).det = 0 ∧
            μ = c * (1 + ((2 * Real.pi / d.ω * ε ^ 2 : ℝ) : ℂ) * y) := by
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
  refine ⟨2 * |Km| / (T * ‖c‖) + T / 2 * BN ^ 2, min 1 (1 / (2 * w0 + 2)),
    lt_min one_pos (by positivity), fun p hp ε hε0 hεδ R hR X hX0 hX => ?_⟩
  set e := d.withN (n p) with he
  have hε1 : ε ≤ 1 := hεδ.trans (min_le_left _ _)
  have hεw : ε < 1 / (2 * w0 + 1) :=
    (hεδ.trans (min_le_right _ _)).trans_lt (one_div_lt_one_div_of_lt (by positivity)
      (by linarith))
  have hm := hKm p hp ε hε0.le hε1 R hR X hX0 hX
  have hNb : ‖e.Nhat‖ ≤ |BN| := (hBN p hp).trans (le_abs_self _)
  have hNb' : ‖e.Nhat‖ ^ 2 ≤ BN ^ 2 := by
    rw [← sq_abs BN]; exact pow_le_pow_left₀ (norm_nonneg _) hNb 2
  have hWV : ‖e.W 0‖ + ‖e.V 0‖ + ‖e.W 0‖ * ‖e.V 0‖ ≤ w0 := by
    have hV : ‖e.V 0‖ ≤ |BV| := (hBV p hp).trans (le_abs_self _)
    have hWe : e.W 0 = d.W 0 := rfl
    rw [hWe, hw0]
    gcongr
  -- the frame and the slow flow
  have hexp : NormedSpace.exp (T • diagonal d.lam) = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Data.exp_smul_diagonal]
    ext i j
    simp only [diagonal_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
    split_ifs with h
    · rw [h, hT, hc]; ring
    · ring
  set N := e.Nhat with hNd
  have hslow : e.slow ε = ((ε : ℂ) ^ 2) • N := by
    rw [Data.slow, show e.Mhat = d.Mhat from rfl, hM, smul_zero, zero_add]
  set C₀ := e.nearId ε 0 with hC₀
  have hC0h : ‖C₀ - 1‖ ≤ 1 / 2 := e.nearId_half hε0.le hε1 hWV hεw
  obtain ⟨-, hinv', hinv, hinvn⟩ := SecondOrderAveraging.near_one hC0h
  set Q := C₀⁻¹ * X T * C₀ with hQ
  have hTe : (0 : ℝ) < T * ε ^ 2 := by positivity
  have hTe' : ((T * ε ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hTe.ne'
  set Z := ((T * ε ^ 2 : ℝ) : ℂ)⁻¹ • (c⁻¹ • Q - 1) with hZ
  have hQZ : Q = c • (1 + ((T * ε ^ 2 : ℝ) : ℂ) • Z) := by
    rw [hZ, smul_smul, mul_inv_cancel₀ hTe', one_smul, add_sub_cancel, smul_smul,
      mul_inv_cancel₀ hc0, one_smul]
  have hXQ : X T * C₀ = C₀ * Q := by
    rw [hQ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv', Matrix.one_mul]
  refine ⟨Z, ?_, fun y hy => ?_, fun μ v hv hμv => ?_⟩
  · -- `Z` is within `C' ε` of `N̂`
    have hflow : e.flow2 ε T = 1 + ((T * ε ^ 2 : ℝ) : ℂ) • N +
        ((T : ℂ) ^ 2 / 2 * (ε : ℂ) ^ 4) • (N * N) := by
      rw [Data.flow2, hslow, smul_mul_smul_comm, smul_smul, smul_smul]
      push_cast
      congr 2
      ring
    have hD : C₀⁻¹ * (X T * C₀ - C₀ * NormedSpace.exp (T • diagonal d.lam) * e.flow2 ε T) =
        Q - c • e.flow2 ε T := by
      rw [hexp, Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc, Matrix.mul_sub, Matrix.mul_smul,
        ← Matrix.mul_assoc C₀⁻¹ C₀, hinv, Matrix.one_mul, ← Matrix.mul_assoc]
    have e1 : Z - N = ((T * ε ^ 2 : ℝ) : ℂ)⁻¹ • c⁻¹ • (C₀⁻¹ * (X T * C₀ - C₀ *
        NormedSpace.exp (T • diagonal d.lam) * e.flow2 ε T)) +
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
    have h1 : ‖C₀⁻¹ * (X T * C₀ - C₀ * NormedSpace.exp (T • diagonal d.lam) * e.flow2 ε T)‖ ≤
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
        ‖C₀⁻¹ * (X T * C₀ - C₀ * NormedSpace.exp (T • diagonal d.lam) * e.flow2 ε T)‖) ≤
        2 * |Km| / (T * ‖c‖) * ε := by
      calc _ ≤ (T * ε ^ 2)⁻¹ * (‖c‖⁻¹ * (2 * (|Km| * ε ^ 3))) := by gcongr
        _ = 2 * |Km| / (T * ‖c‖) * ε := by field_simp
    have h4 : T / 2 * ε ^ 2 * ‖N * N‖ ≤ T / 2 * BN ^ 2 * ε := by
      have : ‖N * N‖ ≤ BN ^ 2 := (norm_mul_le _ _).trans (by rw [← sq]; exact hNb')
      have hε2 : ε ^ 2 ≤ ε := pow_le_of_le_one hε0.le hε1 two_ne_zero
      calc T / 2 * ε ^ 2 * ‖N * N‖ ≤ T / 2 * ε * BN ^ 2 := by gcongr
        _ = _ := by ring
    rw [add_mul]
    exact add_le_add h3 h4
  · -- an eigenvalue of `Z` gives a multiplier
    obtain ⟨u, hu, hZu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hy
    have hZu' : Z *ᵥ u = y • u := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hZu
      exact hZu.symm
    refine ⟨C₀ *ᵥ u, fun h0 => hu ?_, ?_⟩
    · rw [← one_mulVec u, ← hinv, ← mulVec_mulVec, h0, mulVec_zero]
    · have hQu : Q *ᵥ u = (c * (1 + ((T * ε ^ 2 : ℝ) : ℂ) * y)) • u := by
        rw [hQZ, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, hZu', smul_smul]
        ext i
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      rw [mulVec_mulVec, hXQ, ← mulVec_mulVec, hQu, mulVec_smul]
  · -- a multiplier gives an eigenvalue of `Z`
    have hu : C₀⁻¹ *ᵥ v ≠ 0 := fun h0 => hv (by
      rw [← one_mulVec v, ← hinv', ← mulVec_mulVec, h0, mulVec_zero])
    have hQu : Q *ᵥ (C₀⁻¹ *ᵥ v) = μ • (C₀⁻¹ *ᵥ v) := by
      rw [hQ, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hinv', Matrix.mul_one,
        ← mulVec_mulVec, hμv, mulVec_smul]
    have hcτ : c * ((T * ε ^ 2 : ℝ) : ℂ) ≠ 0 := mul_ne_zero hc0 hTe'
    refine ⟨(μ / c - 1) / ((T * ε ^ 2 : ℝ) : ℂ),
      Matrix.exists_mulVec_eq_zero_iff.1 ⟨C₀⁻¹ *ᵥ v, hu, ?_⟩, by field_simp; ring⟩
    rw [hZ, sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec, sub_mulVec, smul_mulVec,
      one_mulVec, hQu]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    field_simp
    ring

end Pair


section Tongue

/-- **The second-order slow flow of a resonant pair `±jΩ`:** `[[−jb − σ, −jc], [jc, jb − σ]]`
(detuning `b`, coupling `c`, damping `σ`). Its eigenvalues are `−σ ± √(c² − b²)`. -/
def tongueN (b c σ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(I * b) - σ, -(I * c); I * c, I * b - σ]

/-- `tongueN` is continuous in its three real parameters. -/
@[tmio T, powerlib_foundation] theorem continuous_tongueN {P : Type*} [TopologicalSpace P]
    {b c σ : P → ℝ} (hb : Continuous b) (hc : Continuous c) (hσ : Continuous σ) :
    Continuous fun x => tongueN (b x) (c x) (σ x) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [tongueN] <;> fun_prop

/-- `det(y − Z) = (y − m)² − D` with the mean `m = (Z₀₀ + Z₁₁)/2` and the discriminant
`D = ((Z₀₀ − Z₁₁)/2)² + Z₀₁Z₁₀`. -/
@[tmio T, powerlib_foundation] private theorem det_sub_two (Z : Matrix (Fin 2) (Fin 2) ℂ)
    (y : ℂ) : (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Z).det =
      (y - (Z 0 0 + Z 1 1) / 2) ^ 2 - (((Z 0 0 - Z 1 1) / 2) ^ 2 + Z 0 1 * Z 1 0) := by
  rw [det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
    one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
    smul_eq_mul, mul_one, mul_zero]
  ring

/-- A root of `det(y − Z)` is at most `‖Z‖`. -/
@[tmio T, powerlib_foundation] theorem norm_le_of_det {Z : Matrix (Fin 2) (Fin 2) ℂ}
    {y : ℂ} (hy : (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Z).det = 0) : ‖y‖ ≤ ‖Z‖ := by
  obtain ⟨u, hu, hZu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hy
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hZu
  have h := linfty_opNorm_mulVec Z u
  rw [← hZu, norm_smul] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.2 hu)

/-- **The mean and the discriminant of a perturbed `tongueN`.** If `‖Z − tongueN b c σ‖ ≤ δ ≤ 1`
and `|b| + |c| + |σ| ≤ B`, then `|m + σ| ≤ δ` and `|D − (c² − b²)| ≤ (4B + 2)δ` (`det_sub_two`). -/
@[tmio T, powerlib_foundation] private theorem tongue_near {Z : Matrix (Fin 2) (Fin 2) ℂ}
    {b c σ B δ : ℝ} (hZ : ‖Z - tongueN b c σ‖ ≤ δ) (hδ1 : δ ≤ 1) (hB : |b| + |c| + |σ| ≤ B) :
    ‖(Z 0 0 + Z 1 1) / 2 + σ‖ ≤ δ ∧
      ‖((Z 0 0 - Z 1 1) / 2) ^ 2 + Z 0 1 * Z 1 0 - ((c ^ 2 - b ^ 2 : ℝ) : ℂ)‖ ≤
        (4 * B + 2) * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hZ
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have he : ∀ i j, ‖(Z - tongueN b c σ) i j‖ ≤ δ := fun i j =>
    (LTI.entry_le_opNorm _ i j).trans hZ
  have hz : ∀ i j, Z i j = tongueN b c σ i j + (Z - tongueN b c σ) i j := fun i j => by
    rw [Matrix.sub_apply]; ring
  set e := Z - tongueN b c σ
  have n00 : tongueN b c σ 0 0 = -(I * b) - σ := rfl
  have n11 : tongueN b c σ 1 1 = I * b - σ := rfl
  have n01 : tongueN b c σ 0 1 = -(I * c) := rfl
  have n10 : tongueN b c σ 1 0 = I * c := rfl
  have hd : ‖(e 0 0 - e 1 1) / 2‖ ≤ δ := by
    rw [norm_div, Complex.norm_two, div_le_iff₀ two_pos]
    linarith [norm_sub_le (e 0 0) (e 1 1), he 0 0, he 1 1]
  constructor
  · rw [hz 0 0, hz 1 1, n00, n11]
    have : (-(I * b) - σ + e 0 0 + (I * b - σ + e 1 1)) / 2 + σ = (e 0 0 + e 1 1) / 2 := by
      ring
    rw [this, norm_div, Complex.norm_two, div_le_iff₀ two_pos]
    linarith [norm_add_le (e 0 0) (e 1 1), he 0 0, he 1 1]
  · rw [hz 0 0, hz 1 1, hz 0 1, hz 1 0, n00, n11, n01, n10]
    have key : ((-(I * b) - σ + e 0 0 - (I * b - σ + e 1 1)) / 2) ^ 2 +
        (-(I * c) + e 0 1) * (I * c + e 1 0) - ((c ^ 2 - b ^ 2 : ℝ) : ℂ) =
        -(2 * I * b) * ((e 0 0 - e 1 1) / 2) + ((e 0 0 - e 1 1) / 2) ^ 2 +
          -(I * c) * e 1 0 + e 0 1 * (I * c) + e 0 1 * e 1 0 := by
      push_cast
      linear_combination ((b : ℂ) ^ 2 - (c : ℂ) ^ 2) * I_sq
    rw [key]
    have hb2 : ‖-(2 * I * (b : ℂ))‖ ≤ 2 * B := by
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs]
      linarith [abs_nonneg c, abs_nonneg σ]
    have hc1 : ‖-(I * (c : ℂ))‖ ≤ B := by
      rw [norm_neg, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_nonneg b, abs_nonneg σ]
    have hc2 : ‖I * (c : ℂ)‖ ≤ B := by
      rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_nonneg b, abs_nonneg σ]
    calc _ ≤ 2 * B * δ + δ ^ 2 + B * δ + δ * B + δ * δ := by
          refine norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
            (norm_add_le_of_le ?_ ?_) ?_) ?_) ?_
          · rw [norm_mul]; exact mul_le_mul hb2 hd (norm_nonneg _) (by positivity)
          · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hd 2
          · rw [norm_mul]; exact mul_le_mul hc1 (he 1 0) (norm_nonneg _) hB0
          · rw [norm_mul]; exact mul_le_mul (he 0 1) hc2 (norm_nonneg _) hδ0
          · rw [norm_mul]; exact mul_le_mul (he 0 1) (he 1 0) (norm_nonneg _) hδ0
      _ ≤ (4 * B + 2) * δ := by nlinarith

/-- If `‖x‖‖y‖ ≤ e`, one of the factors is at most `√e`. -/
@[tmio T, powerlib_foundation] private theorem le_sqrt_or_le_sqrt {x y : ℂ} {e : ℝ}
    (h : ‖x‖ * ‖y‖ ≤ e) : ‖x‖ ≤ √e ∨ ‖y‖ ≤ √e := by
  by_contra hc
  push Not at hc
  have he : 0 ≤ e := (mul_nonneg (norm_nonneg x) (norm_nonneg y)).trans h
  have := mul_lt_mul'' hc.1 hc.2 (Real.sqrt_nonneg e) (Real.sqrt_nonneg e)
  rw [Real.mul_self_sqrt he] at this
  linarith

/-- If `|s² − D| ≤ e` (`D` real), then `|Re s| ≤ √(max D 0) + √e`. -/
@[tmio T, powerlib_foundation] private theorem abs_re_le_of_sq {s : ℂ} {D e : ℝ}
    (h : ‖s ^ 2 - D‖ ≤ e) : |s.re| ≤ √(max D 0) + √e := by
  rcases le_or_gt 0 D with hD | hD
  · rw [max_eq_left hD]
    have hr0 := Real.sqrt_nonneg D
    have hf : s ^ 2 - (D : ℂ) = (s - (√D : ℝ)) * (s + (√D : ℝ)) := by
      rw [← sub_eq_zero]
      have : ((√D : ℝ) : ℂ) ^ 2 = D := by rw [← ofReal_pow, Real.sq_sqrt hD]
      linear_combination this
    rw [hf, norm_mul] at h
    rcases le_sqrt_or_le_sqrt h with h1 | h1
    · have := (abs_re_le_norm _).trans h1
      rw [sub_re, ofReal_re] at this
      exact abs_le.2 ⟨by linarith [neg_abs_le (s.re - √D)], by linarith [le_abs_self (s.re - √D)]⟩
    · have := (abs_re_le_norm _).trans h1
      rw [add_re, ofReal_re] at this
      exact abs_le.2 ⟨by linarith [neg_abs_le (s.re + √D)], by linarith [le_abs_self (s.re + √D)]⟩
  · rw [max_eq_right hD.le, Real.sqrt_zero, zero_add]
    have hf : s ^ 2 - (D : ℂ) = (s - (√(-D) : ℝ) * I) * (s + (√(-D) : ℝ) * I) := by
      have : ((√(-D) : ℝ) : ℂ) ^ 2 = -D := by
        rw [← ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
      linear_combination -this + ((√(-D) : ℝ) : ℂ) ^ 2 * I_sq
    rw [hf, norm_mul] at h
    rcases le_sqrt_or_le_sqrt h with h1 | h1
    · have := (abs_re_le_norm _).trans h1
      simpa using this
    · have := (abs_re_le_norm _).trans h1
      simpa using this

/-- If `|s² + w²| ≤ e` (`w` real), then `|Im s| ≥ w − √e`. -/
@[tmio T, powerlib_foundation] private theorem abs_im_ge_of_sq {s : ℂ} {w e : ℝ}
    (h : ‖s ^ 2 + (w : ℂ) ^ 2‖ ≤ e) : w - √e ≤ |s.im| := by
  have hf : s ^ 2 + (w : ℂ) ^ 2 = (s - w * I) * (s + w * I) := by
    linear_combination (w : ℂ) ^ 2 * I_sq
  rw [hf, norm_mul] at h
  rcases le_sqrt_or_le_sqrt h with h1 | h1
  · have := (abs_im_le_norm _).trans h1
    simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, zero_mul,
      add_zero] at this
    linarith [neg_abs_le (s.im - w), le_abs_self s.im]
  · have := (abs_im_le_norm _).trans h1
    simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, zero_mul,
      add_zero] at this
    linarith [le_abs_self (s.im + w), neg_abs_le s.im]

/-- If `Re s ≥ 0`, `r > 0` and `|s² − r²| ≤ e`, then `|s − r| ≤ e/r`. -/
@[tmio T, powerlib_foundation] private theorem norm_sub_le_of_sq {s : ℂ} {r e : ℝ} (hr : 0 < r)
    (hs : 0 ≤ s.re) (h : ‖s ^ 2 - (r : ℂ) ^ 2‖ ≤ e) : ‖s - r‖ ≤ e / r := by
  have hf : s ^ 2 - (r : ℂ) ^ 2 = (s - r) * (s + r) := by ring
  rw [hf, norm_mul] at h
  have h1 : r ≤ ‖s + r‖ := by
    have := re_le_norm (s + r)
    rw [add_re, ofReal_re] at this
    linarith
  rw [le_div_iff₀ hr]
  nlinarith [norm_nonneg (s - r)]

/-- **A root in the right half-plane.** If `‖Z − tongueN b c σ‖ ≤ δ ≤ 1`, `|b| + |c| + |σ| ≤ B`,
`σ ≥ 0`, `r² = c² − b²` with `σ + κ ≤ r` (`κ > 0`) and `δ(1 + (4B + 2)/κ) ≤ κ/2`, then
`det(y − Z)` has a root with `Re y ≥ κ/2` (`tongue_near`: the root `m + s` with `Re s ≥ 0` is
within `(4B + 2)δ/κ` of `−σ + r`). -/
@[tmio T, powerlib_foundation] theorem tongue_root_unstable {Z : Matrix (Fin 2) (Fin 2) ℂ}
    {b c σ B δ κ r : ℝ} (hZ : ‖Z - tongueN b c σ‖ ≤ δ) (hδ1 : δ ≤ 1) (hB : |b| + |c| + |σ| ≤ B)
    (hκ : 0 < κ) (hσ : 0 ≤ σ) (hr : r ^ 2 = c ^ 2 - b ^ 2) (hσr : σ + κ ≤ r)
    (hδ : δ * (1 + (4 * B + 2) / κ) ≤ κ / 2) :
    ∃ y : ℂ, (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Z).det = 0 ∧ κ / 2 ≤ y.re := by
  obtain ⟨hm, hD⟩ := tongue_near hZ hδ1 hB
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hZ
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have hr0 : κ ≤ r := by linarith
  obtain ⟨s0, hs0⟩ := IsAlgClosed.exists_eq_mul_self (((Z 0 0 - Z 1 1) / 2) ^ 2 + Z 0 1 * Z 1 0)
  obtain ⟨s, hs, hsre⟩ : ∃ s : ℂ, s ^ 2 = ((Z 0 0 - Z 1 1) / 2) ^ 2 + Z 0 1 * Z 1 0 ∧
      0 ≤ s.re := by
    rcases le_total 0 s0.re with h | h
    · exact ⟨s0, by rw [hs0, sq], h⟩
    · exact ⟨-s0, by rw [hs0]; ring, by rw [neg_re]; linarith⟩
  refine ⟨(Z 0 0 + Z 1 1) / 2 + s, ?_, ?_⟩
  · rw [det_sub_two, add_sub_cancel_left, hs, sub_self]
  · have hsr : ‖s ^ 2 - ((r : ℝ) : ℂ) ^ 2‖ ≤ (4 * B + 2) * δ := by
      rw [hs, ← ofReal_pow, hr]; exact hD
    have h1 := norm_sub_le_of_sq (hκ.trans_le hr0) hsre hsr
    have h2 : (4 * B + 2) * δ / r ≤ (4 * B + 2) * δ / κ :=
      div_le_div_of_nonneg_left (by positivity) hκ hr0
    have h3 : r - (4 * B + 2) * δ / κ ≤ s.re := by
      have := (abs_re_le_norm (s - r)).trans (h1.trans h2)
      rw [sub_re, ofReal_re] at this
      linarith [neg_abs_le (s.re - r)]
    have h4 : -σ - δ ≤ ((Z 0 0 + Z 1 1) / 2).re := by
      have := (abs_re_le_norm _).trans hm
      rw [add_re, ofReal_re] at this
      linarith [neg_abs_le (((Z 0 0 + Z 1 1) / 2).re + σ)]
    rw [add_re]
    have h5 : δ * (1 + (4 * B + 2) / κ) = δ + (4 * B + 2) * δ / κ := by
      field_simp
    linarith

/-- **All roots in a left half-plane.** If `‖Z − tongueN b c σ‖ ≤ δ ≤ 1` and
`|b| + |c| + |σ| ≤ B`, every root of `det(y − Z)` has
`Re y ≤ −σ + √(max(c² − b², 0)) + δ + √((4B + 2)δ)` (`tongue_near`). -/
@[tmio T, powerlib_foundation] theorem tongue_root_re_le {Z : Matrix (Fin 2) (Fin 2) ℂ}
    {b c σ B δ : ℝ} (hZ : ‖Z - tongueN b c σ‖ ≤ δ) (hδ1 : δ ≤ 1) (hB : |b| + |c| + |σ| ≤ B)
    {y : ℂ} (hy : (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Z).det = 0) :
    y.re ≤ -σ + √(max (c ^ 2 - b ^ 2) 0) + δ + √((4 * B + 2) * δ) := by
  obtain ⟨hm, hD⟩ := tongue_near hZ hδ1 hB
  rw [det_sub_two, sub_eq_zero] at hy
  have hs : ‖(y - (Z 0 0 + Z 1 1) / 2) ^ 2 - ((c ^ 2 - b ^ 2 : ℝ) : ℂ)‖ ≤ (4 * B + 2) * δ := by
    rw [hy]; exact hD
  have h1 := abs_re_le_of_sq hs
  rw [sub_re] at h1
  have h4 : ((Z 0 0 + Z 1 1) / 2).re ≤ -σ + δ := by
    have := (abs_re_le_norm _).trans hm
    rw [add_re, ofReal_re] at this
    linarith [le_abs_self (((Z 0 0 + Z 1 1) / 2).re + σ)]
  linarith [le_abs_self (y.re - ((Z 0 0 + Z 1 1) / 2).re)]

/-- **Roots off the real axis.** If `‖Z − tongueN b c σ‖ ≤ δ ≤ 1`, `|b| + |c| + |σ| ≤ B` and
`w² = b² − c²`, every root of `det(y − Z)` has `|Im y| ≥ w − √((4B + 2)δ) − δ`
(`tongue_near`). -/
@[tmio T, powerlib_foundation] theorem tongue_root_im_ge {Z : Matrix (Fin 2) (Fin 2) ℂ}
    {b c σ B δ w : ℝ} (hZ : ‖Z - tongueN b c σ‖ ≤ δ) (hδ1 : δ ≤ 1) (hB : |b| + |c| + |σ| ≤ B)
    (hw2 : w ^ 2 = b ^ 2 - c ^ 2) {y : ℂ}
    (hy : (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Z).det = 0) :
    w - √((4 * B + 2) * δ) - δ ≤ |y.im| := by
  obtain ⟨hm, hD⟩ := tongue_near hZ hδ1 hB
  rw [det_sub_two, sub_eq_zero] at hy
  have hs : ‖(y - (Z 0 0 + Z 1 1) / 2) ^ 2 + (w : ℂ) ^ 2‖ ≤ (4 * B + 2) * δ := by
    have e : (w : ℂ) ^ 2 = -((c ^ 2 - b ^ 2 : ℝ) : ℂ) := by
      rw [← ofReal_pow, hw2]; push_cast; ring
    rw [e, ← sub_eq_add_neg, hy]; exact hD
  have h1 := abs_im_ge_of_sq hs
  rw [sub_im] at h1
  have h4 : |((Z 0 0 + Z 1 1) / 2).im| ≤ δ := by
    have := (abs_im_le_norm _).trans hm
    rwa [add_im, ofReal_im, add_zero] at this
  have := abs_sub (y.im) (((Z 0 0 + Z 1 1) / 2).im)
  linarith

/-- **A multiplier inside the unit circle.** If `τ > 0`, `Re y ≤ −κ`, `‖y‖ ≤ Y` and `τY² < κ`,
then `|1 + τy| < 1` (`|1 + τy|² = 1 + 2τ Re y + τ²|y|²`). -/
@[tmio T, powerlib_foundation] theorem norm_one_add_lt_one {τ κ Y : ℝ} {y : ℂ} (hτ : 0 < τ)
    (hre : y.re ≤ -κ) (hy : ‖y‖ ≤ Y) (hτY : τ * Y ^ 2 < κ) : ‖1 + (τ : ℂ) * y‖ < 1 := by
  have h1 : ‖1 + (τ : ℂ) * y‖ ^ 2 = 1 + 2 * τ * y.re + τ ^ 2 * ‖y‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, re_ofReal_mul, add_im, one_im, im_ofReal_mul]
    ring
  have h2 : ‖y‖ ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have h3 : ‖1 + (τ : ℂ) * y‖ ^ 2 < 1 := by
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg τ), mul_le_mul_of_nonneg_left hre hτ.le,
      mul_lt_mul_of_pos_left hτY hτ]
  nlinarith [norm_nonneg (1 + (τ : ℂ) * y)]

end Tongue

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

/-- **The modal data of the time-scaled damped Mathieu system** (`modalPump`): `Λ = diag(jΩ, −jΩ)`,
the pump `Re{A₁ e^{jΩt}}` with `A₁ = Element.mathieuA₁ 1 p`, no constant first-order term, and the
constant `ε²` term `σ̂ diag(0, −2) − (a/Ω) A₀` (the damping `2ε²σ̂φ̇` and the offset of the time
scaling, `monodromy_detuned2`). -/
def mathieuData (Ω p a σ : ℝ) : Data (Fin 2) (Fin 3) Unit :=
  modalPump (modalL Ω) (modalR Ω) (modalLam Ω) 0 (mathieuA₁ 1 p) Ω Finset.univ (fun _ => 0)
    (fun _ => (σ • !![0, 0; 0, -2] - (a / Ω) • mathieuA₀ 0 Ω).map (algebraMap ℝ ℂ))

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

@[tmio T, powerlib_foundation] private theorem mathieuData_eq {Ω : ℝ} (hΩ : Ω ≠ 0) (p a σ : ℝ) :
    mathieuData Ω p a σ = SecondOrderAveraging.pump (modalLam Ω) 0 (modalG Ω p) (modalG Ω p) Ω
      Finset.univ (fun _ => 0) (fun _ => !![-(a * I) - σ, (σ : ℂ); (σ : ℂ), a * I - σ]) := by
  have h : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ
  have h1 : modalL Ω * (mathieuA₁ 1 p) * modalR Ω = modalG Ω p := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [modalL, modalR, modalG, mathieuLeft, mathieuRight, mathieuEig, mathieuA₁,
        Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  have h2 : modalL Ω * (mathieuA₁ 1 p).map (starRingEnd ℂ) * modalR Ω = modalG Ω p := by
    rw [← h1]; congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [mathieuA₁]
  have h3 : modalL Ω * (σ • !![0, 0; 0, -2] - (a / Ω) • mathieuA₀ 0 Ω).map (algebraMap ℝ ℂ) *
      modalR Ω = !![-(a * I) - σ, (σ : ℂ); (σ : ℂ), a * I - σ] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [modalL, modalR, mathieuLeft, mathieuRight, mathieuEig, mathieuA₀,
        Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct] <;> field_simp <;> ring_nf <;>
      simp [I_sq] <;> ring_nf
  simp only [mathieuData, modalPump, h1, h2, h3, Matrix.map_zero _ (map_zero _), Matrix.mul_zero,
    Matrix.zero_mul]

@[tmio T, powerlib_foundation] private theorem mem_res_freq {Ω : ℝ} (hΩ : Ω ≠ 0) {γ : Type*}
    (f : γ → ℤ) (x : γ) (i j : Fin 2) :
    (i, j) ∈ resSet (modalLam Ω) (SecondOrderAveraging.freq f Ω x) ↔
      f x = ![![0, 2], ![-2, 0]] i j :=
  mem_res hΩ (f x) i j

/-- The first-order slow flow of the pair vanishes: `M̂ = 0` (the pump harmonics `±1` are not
resonant on `±jΩ`, whose differences are `0`, `±2jΩ`). -/
@[tmio T, powerlib_foundation] theorem mathieuData_Mhat {Ω : ℝ} (hΩ : Ω ≠ 0) (p a σ : ℝ) :
    (mathieuData Ω p a σ).Mhat = 0 := by
  rw [mathieuData_eq hΩ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Data.Mhat, secular, resCoeff, SecondOrderShift.resPart, Matrix.sum_apply,
      mem_res_freq hΩ, Fin.sum_univ_three, SecondOrderAveraging.pump]

/-- **The second-order slow flow of the pair** (the explicit `S₂`):
`N̂ = tongueN b c σ̂ = [[−jb − σ̂, −jc], [jc, jb − σ̂]]` with `b = a + p²/(12Ω³)`,
`c = p²/(8Ω³)`. The off-diagonal entries are the harmonics `±2` of the products of the pump with
the first generator, the diagonal holds the detuning `∓ja`, the damping `−σ̂` and the mean of
those products (`SecondOrderAveraging.pump_Nhat_diag_mathieu`: `s₂ = ∓jp²/(12Ω³)`); the
off-diagonal damping entries `σ̂` are not resonant. -/
@[tmio T, powerlib_foundation] theorem mathieuData_Nhat {Ω : ℝ} (hΩ : Ω ≠ 0) (p a σ : ℝ) :
    (mathieuData Ω p a σ).Nhat =
      tongueN (a + p ^ 2 / (12 * Ω ^ 3)) (p ^ 2 / (8 * Ω ^ 3)) σ := by
  have h : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ
  rw [mathieuData_eq hΩ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Data.Nhat, secular, resCoeff, SecondOrderShift.resPart, Matrix.sum_apply,
      of_apply, mem_res_freq hΩ, Data.idx₂, Finset.sum_disjSum, Finset.univ_product_univ,
      Fintype.sum_prod_type, Fin.sum_univ_three, Data.f₂', Data.n₂, Sum.elim_inl, Sum.elim_inr,
      SecondOrderAveraging.pump, genCoeff, SecondOrderShift.gen, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [modalG, modalLam, mathieuEig, SecondOrderAveraging.freq, tongueN] <;>
    field_simp <;> ring

/-- **The damped Mathieu system.** `physJ (Element.mathieuA₀ 0 Ω) 0 (Element.mathieuA₁ 1 p)
(σ̂ diag(0, −2)) ω ε` is the state matrix of `φ̈ + 2ε²σ̂φ̇ + (Ω² + εp cos ωt)φ = 0` in the state
`(φ, φ̇)`. -/
@[tmio T, powerlib_foundation] theorem mathieu_physJ (Ω p σ ω ε t : ℝ) :
    physJ (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (fun _ _ => σ • !![0, 0; 0, -2]) ω ε t =
      !![0, 1; -(Ω ^ 2 + ε * p * Real.cos (ω * t)), -(2 * ε ^ 2 * σ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [physJ, mathieuA₀, mathieuA₁, modReal, NormalForm.pumpRe] <;> ring

/-- The undamped Mathieu system is Hamiltonian for `G = [[0, 1], [−1, 0]]`. -/
@[tmio T, powerlib_foundation] private theorem mathieu_hamiltonian (Ω p ω ε t : ℝ) :
    (physJ (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (fun _ _ => 0) ω ε t)ᵀ * !![0, 1; -1, 0] +
      !![0, 1; -1, 0] * physJ (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (fun _ _ => 0) ω ε t = 0 := by
  have e : (fun (_ _ : ℝ) => (0 : Matrix (Fin 2) (Fin 2) ℝ)) =
      fun (_ _ : ℝ) => (0 : ℝ) • (!![0, 0; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ) := by
    funext; simp
  rw [e, mathieu_physJ]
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

/-- **A non-real multiplier makes the undamped Mathieu monodromy elliptic.** If the monodromy of
the undamped system has an eigenvalue `μ` with `Im μ ≠ 0`, then every multiplier lies on the
unit circle and the powers of the monodromy are bounded: the monodromy is real with
determinant one (Hamiltonian, `KreinStrongStability.transition_preserves`), so its trace is in
`(−2, 2)` (`abs_trace_lt_two_of_nonreal`, `KreinGroups.pow_bounded_elliptic`,
`KreinGroups.norm_eq_one_of_pow_bounded`). -/
@[tmio T, powerlib_foundation] private theorem mathieu_elliptic (Ω p ω ε T : ℝ) {μ : ℂ}
    {v : Fin 2 → ℂ} (hv : v ≠ 0) (hMv : (Periodic.monodromy (physJ (mathieuA₀ 0 Ω) 0
      (mathieuA₁ 1 p) (fun _ _ => 0) ω ε) T 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v)
    (him : μ.im ≠ 0) :
    (∀ (μ : ℂ) (y : Fin 2 → ℂ), y ≠ 0 → (Periodic.monodromy (physJ (mathieuA₀ 0 Ω) 0
        (mathieuA₁ 1 p) (fun _ _ => 0) ω ε) T 0).map (algebraMap ℝ ℂ) *ᵥ y = μ • y →
          ‖μ‖ = 1) ∧
      ∃ K, ∀ (k : ℕ) (y : Fin 2 → ℂ), ‖((Periodic.monodromy (physJ (mathieuA₀ 0 Ω) 0
        (mathieuA₁ 1 p) (fun _ _ => 0) ω ε) T 0).map (algebraMap ℝ ℂ) ^ k) *ᵥ y‖ ≤
          K * ‖y‖ := by
  set A := physJ (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (fun _ _ => 0) ω ε with hA
  have hAc : Continuous A :=
    CombinationDetuned.continuous_physJ _ _ _ _ (Rm := fun _ _ => 0) continuous_const
  have hH : ∀ t, (A t)ᵀ * !![0, 1; -1, 0] + !![0, 1; -1, 0] * A t = 0 :=
    fun t => mathieu_hamiltonian Ω p ω ε t
  set Mo := Periodic.monodromy A T 0 with hMo
  have hdet : Mo.det = 1 := by
    apply det_eq_one_of_form
    have := KreinStrongStability.transition_preserves hAc hH (0 + T) 0
    simpa [hMo, Periodic.monodromy] using this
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

/-- **The damped Mathieu multipliers, uniformly over a compact set of offsets and dampings.** Let
`Ω > 0` and `S ⊆ ℝ²` compact (points `(a, σ̂)`). There is `C'` such that for all small `ε > 0`
and every `(a, σ̂) ∈ S`, some `Z` with `‖Z − tongueN b c σ̂‖ ≤ C'ε`
(`b = a + p²/(12Ω³)`, `c = p²/(8Ω³)`) describes the monodromy of
`φ̈ + 2ε²σ̂φ̇ + (Ω² + εp cos((Ω + ε²a)t))φ = 0` over `2π/(Ω + ε²a)` exactly: its multipliers
are the numbers `1 + (2π/Ω)ε²y` with `det(y − Z) = 0` (`monodromy_detuned2`,
`SecondOrderAveraging.physJ_modal`, `pair_family`, `mathieuData_Nhat`). -/
@[tmio T, powerlib_foundation] theorem mathieu_pair {Ω : ℝ} (hΩ : 0 < Ω) (p : ℝ)
    {S : Set (ℝ × ℝ)} (hS : IsCompact S) :
    ∃ C' : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ S, ∃ Z : Matrix (Fin 2) (Fin 2) ℂ,
      ‖Z - tongueN (q.1 + p ^ 2 / (12 * Ω ^ 3)) (p ^ 2 / (8 * Ω ^ 3)) q.2‖ ≤ C' * ε ∧
      (∀ y : ℂ, (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Z).det = 0 → ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        (Periodic.monodromy (physJ (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p)
          (fun _ _ => q.2 • !![0, 0; 0, -2]) (Ω + ε ^ 2 * q.1) ε)
          (2 * Real.pi / (Ω + ε ^ 2 * q.1)) 0).map (algebraMap ℝ ℂ) *ᵥ v =
          (1 + ((2 * Real.pi / Ω * ε ^ 2 : ℝ) : ℂ) * y) • v) ∧
      ∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 → (Periodic.monodromy (physJ (mathieuA₀ 0 Ω) 0
          (mathieuA₁ 1 p) (fun _ _ => q.2 • !![0, 0; 0, -2]) (Ω + ε ^ 2 * q.1) ε)
          (2 * Real.pi / (Ω + ε ^ 2 * q.1)) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v →
        ∃ y : ℂ, (y • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Z).det = 0 ∧
          μ = 1 + ((2 * Real.pi / Ω * ε ^ 2 : ℝ) : ℂ) * y := by
  have hΩ0 := hΩ.ne'
  have hΩc : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩ0
  obtain ⟨hLR, hRL, hΛ⟩ := modal_LR hΩ0
  obtain ⟨R0, hR0⟩ := hS.isBounded.exists_norm_le
  obtain ⟨ε2, C2, hε2, hbd⟩ := detunedRem2_bound (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p)
    (Rm := fun _ _ => 0) (CR := 0) hΩ one_pos (fun _ _ _ => continuous_const)
    (fun _ _ _ _ => by simp) R0 (R0 * ‖(!![0, 0; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ)‖)
  set d := mathieuData Ω p 0 0 with hd
  set nf : ℝ × ℝ → Unit → Matrix (Fin 2) (Fin 2) ℂ := fun q _ => modalL Ω *
    (q.2 • !![0, 0; 0, -2] - (q.1 / Ω) • mathieuA₀ 0 Ω).map (algebraMap ℝ ℂ) * modalR Ω
    with hnf
  have hn : ∀ b ∈ d.K₂, Continuous fun q => nf q b := fun _ _ =>
    (continuous_const.matrix_mul (((continuous_snd.smul continuous_const).sub
      ((continuous_fst.div_const Ω).smul continuous_const)).matrix_map
        (continuous_algebraMap ℝ ℂ))).matrix_mul continuous_const
  have hc : ∀ i, cexp ((2 * Real.pi / d.ω : ℝ) * d.lam i) = 1 := by
    have hl : d.lam = modalLam Ω := rfl
    have hw : d.ω = Ω := rfl
    simp only [hl, hw]
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have e : ((2 * Real.pi / Ω : ℝ) : ℂ) * modalLam Ω 0 = 2 * Real.pi * I := by
        simp [modalLam, mathieuEig]; field_simp
      rw [e, Complex.exp_two_pi_mul_I]
    · have e : ((2 * Real.pi / Ω : ℝ) : ℂ) * modalLam Ω 1 = -(2 * Real.pi * I) := by
        simp [modalLam, mathieuEig]; field_simp
      rw [e, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  obtain ⟨C', ε₀, hε₀, hP⟩ := pair_family d hΩ one_ne_zero hc (mathieuData_Mhat hΩ0 p 0 0) hn
    hS (‖modalL Ω‖ * C2 * ‖modalR Ω‖)
  refine ⟨C', ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε₀ hε2)] with ε ⟨hε0, hεε⟩ q hq
  have hεa : ε ≤ ε₀ := hεε.le.trans (min_le_left _ _)
  have hεb : ε ≤ ε2 := hεε.le.trans (min_le_right _ _)
  have hq1 : |q.1| ≤ R0 := (norm_fst_le q).trans (hR0 q hq)
  have hq2 : ‖q.2 • (!![0, 0; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤
      R0 * ‖(!![0, 0; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((norm_snd_le q).trans (hR0 q hq)) (norm_nonneg _)
  obtain ⟨hpos, hcont, hbd'⟩ := hbd q.1 hq1
  obtain ⟨hp, -, -⟩ := hpos ε hε0 hεb
  have hp0 : 0 < Ω + ε ^ 2 * q.1 := by linarith
  have hm := monodromy_detuned2 (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p)
    (q.2 • !![0, 0; 0, -2]) (fun _ _ => 0) hΩ hp0 continuous_const
  simp only [smul_zero, add_zero] at hm
  rw [hm]
  have hRc : Continuous fun s => q.2 • !![0, 0; 0, -2] - (q.1 / Ω) • mathieuA₀ 0 Ω +
      ε • detunedRem2 (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (q.2 • !![0, 0; 0, -2])
        (fun _ _ => 0) Ω q.1 ε s :=
    continuous_const.add ((hcont _ ε hε0 hεb).const_smul ε)
  obtain ⟨Y, hY0, hY, hiff⟩ := SecondOrderAveraging.physJ_modal (modalL Ω) (modalR Ω) hLR hRL hΛ
    0 (mathieuA₁ 1 p) Ω (Finset.univ : Finset Unit) (fun _ => 0)
    (fun _ => (q.2 • !![0, 0; 0, -2] - (q.1 / Ω) • mathieuA₀ 0 Ω).map (algebraMap ℝ ℂ))
    (Rm := fun ε s => q.2 • !![0, 0; 0, -2] - (q.1 / Ω) • mathieuA₀ 0 Ω +
      ε • detunedRem2 (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (q.2 • !![0, 0; 0, -2])
        (fun _ _ => 0) Ω q.1 ε s) (ε := ε) hRc
    (R₃ := fun t => (detunedRem2 (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (q.2 • !![0, 0; 0, -2])
      (fun _ _ => 0) Ω q.1 ε t).map (algebraMap ℝ ℂ))
    (fun t => by
      ext i j
      simp [SecondOrderAveraging.trig]) (2 * Real.pi / Ω)
  have hR : ∀ t ∈ Icc 0 (2 * Real.pi / d.ω), ‖modalL Ω *
      (detunedRem2 (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (q.2 • !![0, 0; 0, -2])
        (fun _ _ => 0) Ω q.1 ε t).map (algebraMap ℝ ℂ) * modalR Ω‖ ≤
        ‖modalL Ω‖ * C2 * ‖modalR Ω‖ := fun t _ => by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (norm_nonneg _))
    rw [LTI.norm_map_algebraMap]
    exact hbd' _ hq2 ε hε0 hεb t
  obtain ⟨Z, hZ, h1, h2⟩ := hP q hq ε hε0 hεa _ hR Y hY0 hY
  refine ⟨Z, ?_, fun y hy => ?_, fun μ v hv hμv => ?_⟩
  · rw [← mathieuData_Nhat hΩ0]
    exact hZ
  · obtain ⟨w, hw, hYw⟩ := h1 y hy
    obtain ⟨v, hv, hMv⟩ := (hiff _).2 ⟨w, hw, hYw⟩
    refine ⟨v, hv, ?_⟩
    rw [hMv, one_mul]
    rfl
  · obtain ⟨w, hw, hYw⟩ := (hiff μ).1 ⟨v, hv, hμv⟩
    obtain ⟨y, hy, hμ⟩ := h2 μ w hw hYw
    exact ⟨y, hy, by rw [hμ, one_mul]; rfl⟩

/-- `ε ↦ f(ε)` with `f` continuous and `f(0) = 0` is eventually at most `η > 0` as `ε → 0⁺`. -/
@[tmio T, powerlib_foundation] theorem eventually_le_of_continuous {f : ℝ → ℝ}
    (hf : Continuous f) (h0 : f 0 = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε ≤ η :=
  nhdsWithin_le_nhds ((hf.tendsto' 0 0 h0) (Iic_mem_nhds hη))

/-- **The second Mathieu tongue with damping, instability, uniformly.** For
`φ̈ + 2ε²σ̂φ̇ + (Ω² + εp cos ω_p t)φ = 0`, `Ω > 0`, pumped at `ω_p = Ω + ε²a`, let `K` be a
compact set of `(a, σ̂)` with `σ̂ ≥ 0` and `(a + p²/(12Ω³))² + σ̂² < a₂²`, `a₂ = p²/(8Ω³)`
(equivalently `|a + p²/(12Ω³)| < √(a₂² − σ̂²)`). Then for all small `ε > 0`, with one threshold
for all of `K`, the system is Floquet unstable: a multiplier `1 + (2π/Ω)ε²y` with
`Re y ≥ κ/2 > 0` (`mathieu_pair`, `tongue_root_unstable`; `κ` is the minimum over `K` of
`√(a₂² − b²) − σ̂`). -/
@[tmio T, powerlib_foundation] theorem mathieu_tongue_unstable {Ω p : ℝ} (hΩ : 0 < Ω)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hin : ∀ q ∈ K, 0 ≤ q.2 ∧
      (q.1 + p ^ 2 / (12 * Ω ^ 3)) ^ 2 + q.2 ^ 2 < (p ^ 2 / (8 * Ω ^ 3)) ^ 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ K, Periodic.FloquetUnstable
      (physJ (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (fun _ _ => q.2 • !![0, 0; 0, -2])
        (Ω + ε ^ 2 * q.1) ε) (2 * Real.pi / (Ω + ε ^ 2 * q.1)) := by
  set c := p ^ 2 / (8 * Ω ^ 3)
  set k := p ^ 2 / (12 * Ω ^ 3)
  obtain ⟨κ, hκ, hκK⟩ := hK.exists_forall_le' (f := fun q : ℝ × ℝ => √(c ^ 2 - (q.1 + k) ^ 2) - q.2)
    (by fun_prop) (a := 0) (fun q hq => by
      obtain ⟨h0, h⟩ := hin q hq
      have : q.2 < √(c ^ 2 - (q.1 + k) ^ 2) :=
        (Real.lt_sqrt h0).2 (by linarith)
      linarith)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun q : ℝ × ℝ => |q.1 + k| + |c| + |q.2|) (by fun_prop)
  obtain ⟨C', hC'⟩ := mathieu_pair hΩ p hK
  have hB0 : ∀ q ∈ K, |q.1 + k| + |c| + |q.2| ≤ B := fun q hq =>
    (le_abs_self _).trans (hB q hq)
  filter_upwards [hC', eventually_le_of_continuous (f := fun ε => |C'| * ε * (1 +
      (4 * |B| + 2) / κ)) (by fun_prop) (by simp) (half_pos hκ),
    eventually_le_of_continuous (f := fun ε => |C'| * ε) (by fun_prop) (by simp) one_pos,
    self_mem_nhdsWithin] with ε hε hs1 hs2 hε0 q hq
  have hε0' : 0 < ε := hε0
  obtain ⟨Z, hZ, h1, -⟩ := hε q hq
  have hZ' : ‖Z - tongueN (q.1 + k) c q.2‖ ≤ |C'| * ε :=
    hZ.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hε0'.le)
  have hd : 0 ≤ c ^ 2 - (q.1 + k) ^ 2 := by nlinarith [(hin q hq).2, sq_nonneg q.2]
  have hδ : |C'| * ε * (1 + (4 * (|q.1 + k| + |c| + |q.2|) + 2) / κ) ≤ κ / 2 := by
    refine le_trans ?_ hs1
    have := hB0 q hq
    gcongr
    exact this.trans (le_abs_self _)
  obtain ⟨y, hy, hre⟩ := tongue_root_unstable hZ' hs2 le_rfl hκ (hin q hq).1
    (Real.sq_sqrt hd) (by linarith [hκK q hq]) hδ
  obtain ⟨v, hv, hMv⟩ := h1 y hy
  refine ⟨_, LTI.mem_spectrum_iff_exists_eigvec.2 ⟨v, hv, hMv⟩, ?_⟩
  refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
  have hτ : 0 < 2 * Real.pi / Ω * ε ^ 2 := by positivity
  have : 0 < (2 * Real.pi / Ω * ε ^ 2) * y.re := mul_pos hτ (by linarith)
  linarith

/-- **The second Mathieu tongue with damping, stability, uniformly.** For
`φ̈ + 2ε²σ̂φ̇ + (Ω² + εp cos ω_p t)φ = 0`, `Ω > 0`, `ω_p = Ω + ε²a`, let `K` be a compact set of
`(a, σ̂)` with `σ̂ > 0` and `a₂² < (a + p²/(12Ω³))² + σ̂²`. Then for all small `ε > 0`, with one
threshold for all of `K`, every Floquet multiplier has `|μ| < 1`: each is `1 + (2π/Ω)ε²y` with
`Re y ≤ −κ/2` (`mathieu_pair`, `tongue_root_re_le`, `norm_one_add_lt_one`; `κ` is the minimum
over `K` of `σ̂ − √(max(a₂² − b², 0))`). -/
@[tmio T, powerlib_foundation] theorem mathieu_tongue_damped {Ω p : ℝ} (hΩ : 0 < Ω)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hout : ∀ q ∈ K, 0 < q.2 ∧
      (p ^ 2 / (8 * Ω ^ 3)) ^ 2 < (q.1 + p ^ 2 / (12 * Ω ^ 3)) ^ 2 + q.2 ^ 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ K, ∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      (Periodic.monodromy (physJ (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p)
        (fun _ _ => q.2 • !![0, 0; 0, -2]) (Ω + ε ^ 2 * q.1) ε)
        (2 * Real.pi / (Ω + ε ^ 2 * q.1)) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1 := by
  set c := p ^ 2 / (8 * Ω ^ 3)
  set k := p ^ 2 / (12 * Ω ^ 3)
  obtain ⟨κ, hκ, hκK⟩ := hK.exists_forall_le'
    (f := fun q : ℝ × ℝ => q.2 - √(max (c ^ 2 - (q.1 + k) ^ 2) 0)) (by fun_prop) (a := 0)
    (fun q hq => by
      obtain ⟨h0, h⟩ := hout q hq
      have : √(max (c ^ 2 - (q.1 + k) ^ 2) 0) < q.2 := by
        rw [Real.sqrt_lt' h0]
        exact max_lt (by linarith) (by positivity)
      linarith)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun q : ℝ × ℝ => |q.1 + k| + |c| + |q.2|) (by fun_prop)
  obtain ⟨BN, hBN⟩ := hK.exists_bound_of_continuousOn
    (f := fun q : ℝ × ℝ => tongueN (q.1 + k) c q.2)
    (continuous_tongueN (by fun_prop) continuous_const continuous_snd).continuousOn
  obtain ⟨C', hC'⟩ := mathieu_pair hΩ p hK
  have hB0 : ∀ q ∈ K, |q.1 + k| + |c| + |q.2| ≤ |B| := fun q hq =>
    (le_abs_self _).trans ((hB q hq).trans (le_abs_self _))
  filter_upwards [hC', eventually_le_of_continuous (f := fun ε => |C'| * ε +
      √((4 * |B| + 2) * (|C'| * ε))) (by fun_prop) (by simp) (half_pos hκ),
    eventually_le_of_continuous (f := fun ε => |C'| * ε) (by fun_prop) (by simp) one_pos,
    eventually_le_of_continuous (f := fun ε => 2 * Real.pi / Ω * ε ^ 2 * (|BN| + 1) ^ 2)
      (by fun_prop) (by simp) (half_pos (half_pos hκ)),
    self_mem_nhdsWithin] with ε hε hs1 hs2 hs3 hε0 q hq μ v hv hμv
  have hε0' : 0 < ε := hε0
  obtain ⟨Z, hZ, -, h2⟩ := hε q hq
  have hZ' : ‖Z - tongueN (q.1 + k) c q.2‖ ≤ |C'| * ε :=
    hZ.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hε0'.le)
  obtain ⟨y, hy, rfl⟩ := h2 μ v hv hμv
  have hre := tongue_root_re_le hZ' hs2 (hB0 q hq) hy
  have hsq : √((4 * (|q.1 + k| + |c| + |q.2|) + 2) * (|C'| * ε)) ≤
      √((4 * |B| + 2) * (|C'| * ε)) := by
    gcongr
    exact hB0 q hq
  have hre' : y.re ≤ -(κ / 2) := by
    have := hκK q hq
    linarith
  have hy' : ‖y‖ ≤ |BN| + 1 := by
    refine (norm_le_of_det hy).trans ?_
    have h1 : ‖Z‖ ≤ ‖tongueN (q.1 + k) c q.2‖ + |C'| * ε := by
      have := norm_add_le (Z - tongueN (q.1 + k) c q.2) (tongueN (q.1 + k) c q.2)
      rw [sub_add_cancel] at this
      linarith
    linarith [(hBN q hq).trans (le_abs_self BN)]
  have hτ : 0 < 2 * Real.pi / Ω * ε ^ 2 := by positivity
  exact norm_one_add_lt_one hτ hre' hy' (by linarith)

/-- **The second Mathieu tongue, undamped stability, uniformly.** For
`φ̈ + (Ω² + εp cos ω_p t)φ = 0`, `Ω > 0`, `ω_p = Ω + ε²a`, let `K` be a compact set of `a` with
`|a + p²/(12Ω³)| > a₂ = p²/(8Ω³)`. Then for all small `ε > 0`, with one threshold for all of
`K`, every Floquet multiplier lies on the unit circle and the powers of the monodromy are
bounded: a multiplier `1 + (2π/Ω)ε²y` with `|Im y| ≥ w₀/2 > 0` is not real (`mathieu_pair`,
`tongue_root_im_ge`; `w₀` is the minimum over `K` of `√(b² − a₂²)`), and the Hamiltonian
structure makes the monodromy elliptic (`mathieu_elliptic`). -/
@[tmio T, powerlib_foundation] theorem mathieu_tongue_elliptic {Ω p : ℝ} (hΩ : 0 < Ω)
    {K : Set ℝ} (hK : IsCompact K)
    (hout : ∀ a ∈ K, p ^ 2 / (8 * Ω ^ 3) < |a + p ^ 2 / (12 * Ω ^ 3)|) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ K,
      (∀ (μ : ℂ) (y : Fin 2 → ℂ), y ≠ 0 → (Periodic.monodromy (physJ (mathieuA₀ 0 Ω) 0
          (mathieuA₁ 1 p) (fun _ _ => 0) (Ω + ε ^ 2 * a) ε)
          (2 * Real.pi / (Ω + ε ^ 2 * a)) 0).map (algebraMap ℝ ℂ) *ᵥ y = μ • y → ‖μ‖ = 1) ∧
      ∃ C, ∀ (k : ℕ) (y : Fin 2 → ℂ), ‖((Periodic.monodromy (physJ (mathieuA₀ 0 Ω) 0
          (mathieuA₁ 1 p) (fun _ _ => 0) (Ω + ε ^ 2 * a) ε)
          (2 * Real.pi / (Ω + ε ^ 2 * a)) 0).map (algebraMap ℝ ℂ) ^ k) *ᵥ y‖ ≤ C * ‖y‖ := by
  set c := p ^ 2 / (8 * Ω ^ 3)
  set k := p ^ 2 / (12 * Ω ^ 3)
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨w0, hw0, hw0K⟩ := hK.exists_forall_le' (f := fun a => √((a + k) ^ 2 - c ^ 2))
    (by fun_prop) (a := 0) (fun a ha => by
      have h := hout a ha
      have : c ^ 2 < (a + k) ^ 2 := by
        rw [← sq_abs (a + k)]; exact pow_lt_pow_left₀ h hc0 two_ne_zero
      exact Real.sqrt_pos.2 (by linarith))
  have hS : IsCompact (K ×ˢ ({0} : Set ℝ)) := hK.prod isCompact_singleton
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun a => |a + k| + |c| + |(0 : ℝ)|)
    (by fun_prop)
  obtain ⟨C', hC'⟩ := mathieu_pair hΩ p hS
  have hB0 : ∀ a ∈ K, |a + k| + |c| + |(0 : ℝ)| ≤ |B| := fun a ha =>
    (le_abs_self _).trans ((hB a ha).trans (le_abs_self _))
  filter_upwards [hC', eventually_le_of_continuous (f := fun ε => |C'| * ε +
      √((4 * |B| + 2) * (|C'| * ε))) (by fun_prop) (by simp) (half_pos hw0),
    eventually_le_of_continuous (f := fun ε => |C'| * ε) (by fun_prop) (by simp) one_pos,
    self_mem_nhdsWithin] with ε hε hs1 hs2 hε0 a ha
  have hε0' : 0 < ε := hε0
  obtain ⟨Z, hZ, h1, -⟩ := hε (a, 0) ⟨ha, rfl⟩
  have hZ' : ‖Z - tongueN (a + k) c 0‖ ≤ |C'| * ε :=
    hZ.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hε0'.le)
  have e0 : (fun (_ _ : ℝ) => ((a, (0 : ℝ)) : ℝ × ℝ).2 •
      (!![0, 0; 0, -2] : Matrix (Fin 2) (Fin 2) ℝ)) = fun (_ _ : ℝ) => 0 := by
    funext; simp
  simp only [e0] at h1
  obtain ⟨y₁, y₂, hroots⟩ := SecondOrderAveraging.exists_roots_two Z
  have hy : (y₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Z).det = 0 := by rw [hroots]; ring
  obtain ⟨v, hv, hMv⟩ := h1 y₁ hy
  have hd : 0 ≤ (a + k) ^ 2 - c ^ 2 := by
    have := Real.sqrt_pos.1 (hw0.trans_le (hw0K a ha))
    linarith
  have him := tongue_root_im_ge hZ' hs2 (hB0 a ha) (Real.sq_sqrt hd) hy
  have hsq : √((4 * (|a + k| + |c| + |(0 : ℝ)|) + 2) * (|C'| * ε)) ≤
      √((4 * |B| + 2) * (|C'| * ε)) := by
    gcongr
    exact hB0 a ha
  have hw := hw0K a ha
  have hpos : 0 < |y₁.im| := by linarith
  refine mathieu_elliptic Ω p _ ε _ hv hMv ?_
  rw [Complex.add_im, Complex.one_im, zero_add, Complex.im_ofReal_mul]
  have hτ : 0 < 2 * Real.pi / Ω * ε ^ 2 := by positivity
  exact mul_ne_zero hτ.ne' (abs_pos.1 hpos)

/-- **The second Mathieu tongue, instability.** For `φ̈ + (Ω² + εp cos ω_p t)φ = 0`, `Ω > 0`,
pumped at `ω_p = Ω + ε²a` with `|a + p²/(12Ω³)| < p²/(8Ω³)`, the system is Floquet unstable for
all small `ε > 0` (`mathieu_tongue_unstable` with `K = {(a, 0)}`). -/
@[tmio T, powerlib_foundation] theorem mathieu_second_unstable {Ω p a : ℝ} (hΩ : 0 < Ω)
    (ha : |a + p ^ 2 / (12 * Ω ^ 3)| < p ^ 2 / (8 * Ω ^ 3)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
      (physJ (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (fun _ _ => 0) (Ω + ε ^ 2 * a) ε)
      (2 * Real.pi / (Ω + ε ^ 2 * a)) := by
  have h := mathieu_tongue_unstable hΩ (p := p) (K := {(a, 0)}) isCompact_singleton
    (fun q hq => by
    rw [mem_singleton_iff] at hq
    subst hq
    refine ⟨le_rfl, ?_⟩
    have := abs_nonneg (a + p ^ 2 / (12 * Ω ^ 3))
    simp only
    nlinarith [sq_abs (a + p ^ 2 / (12 * Ω ^ 3))])
  filter_upwards [h] with ε hε
  have := hε (a, 0) rfl
  simpa using this

/-- **The second Mathieu tongue, stability.** For `φ̈ + (Ω² + εp cos ω_p t)φ = 0`, `Ω > 0`,
pumped at `ω_p = Ω + ε²a` with `|a + p²/(12Ω³)| > p²/(8Ω³)`, for all small `ε > 0` every
Floquet multiplier lies on the unit circle and the powers of the monodromy are bounded
(`mathieu_tongue_elliptic` with `K = {a}`). -/
@[tmio T, powerlib_foundation] theorem mathieu_second_stable {Ω p a : ℝ} (hΩ : 0 < Ω)
    (ha : p ^ 2 / (8 * Ω ^ 3) < |a + p ^ 2 / (12 * Ω ^ 3)|) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ (μ : ℂ) (y : Fin 2 → ℂ), y ≠ 0 → (Periodic.monodromy (physJ (mathieuA₀ 0 Ω) 0
          (mathieuA₁ 1 p) (fun _ _ => 0) (Ω + ε ^ 2 * a) ε)
          (2 * Real.pi / (Ω + ε ^ 2 * a)) 0).map (algebraMap ℝ ℂ) *ᵥ y = μ • y → ‖μ‖ = 1) ∧
      ∃ K, ∀ (k : ℕ) (y : Fin 2 → ℂ), ‖((Periodic.monodromy (physJ (mathieuA₀ 0 Ω) 0
          (mathieuA₁ 1 p) (fun _ _ => 0) (Ω + ε ^ 2 * a) ε)
          (2 * Real.pi / (Ω + ε ^ 2 * a)) 0).map (algebraMap ℝ ℂ) ^ k) *ᵥ y‖ ≤ K * ‖y‖ := by
  filter_upwards [mathieu_tongue_elliptic hΩ (p := p) isCompact_singleton
    (fun b hb => by rw [mem_singleton_iff] at hb; subst hb; exact ha)] with ε hε
  exact hε a rfl

/-- **The damped second tongue** (`σ = ε²σ̂`, `σ̂ > 0`, `a₂ = p²/(8Ω³)`): for
`φ̈ + 2ε²σ̂φ̇ + (Ω² + εp cos ω_p t)φ = 0`, `ω_p = Ω + ε²a`, the system is Floquet unstable for all
small `ε` when `|a + p²/(12Ω³)| < √(a₂² − σ̂²)`, and every multiplier has `|μ| < 1` for all
small `ε` when `|a + p²/(12Ω³)| > √(a₂² − σ̂²)` or `σ̂ > a₂` (`mathieu_tongue_unstable`,
`mathieu_tongue_damped` with `K = {(a, σ̂)}`). The tongue shrinks to the half-width
`√(a₂² − σ̂²)` about the same centre and closes at `σ̂ = a₂`. -/
@[tmio T, powerlib_foundation] theorem mathieu_damped_tongue {Ω p a σ : ℝ} (hΩ : 0 < Ω)
    (hσ : 0 < σ) :
    (|a + p ^ 2 / (12 * Ω ^ 3)| < √((p ^ 2 / (8 * Ω ^ 3)) ^ 2 - σ ^ 2) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), Periodic.FloquetUnstable
        (physJ (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p) (fun _ _ => σ • !![0, 0; 0, -2])
          (Ω + ε ^ 2 * a) ε) (2 * Real.pi / (Ω + ε ^ 2 * a))) ∧
    (√((p ^ 2 / (8 * Ω ^ 3)) ^ 2 - σ ^ 2) < |a + p ^ 2 / (12 * Ω ^ 3)| ∨
        p ^ 2 / (8 * Ω ^ 3) < σ →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
        (Periodic.monodromy (physJ (mathieuA₀ 0 Ω) 0 (mathieuA₁ 1 p)
          (fun _ _ => σ • !![0, 0; 0, -2]) (Ω + ε ^ 2 * a) ε)
          (2 * Real.pi / (Ω + ε ^ 2 * a)) 0).map (algebraMap ℝ ℂ) *ᵥ v = μ • v → ‖μ‖ < 1) := by
  set c := p ^ 2 / (8 * Ω ^ 3)
  set b := a + p ^ 2 / (12 * Ω ^ 3)
  have hc0 : 0 ≤ c := by positivity
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hpos : 0 < c ^ 2 - σ ^ 2 := Real.sqrt_pos.1 ((abs_nonneg b).trans_lt h)
    have hb : b ^ 2 < c ^ 2 - σ ^ 2 := by
      have := pow_lt_pow_left₀ h (abs_nonneg b) two_ne_zero
      rwa [sq_abs, Real.sq_sqrt hpos.le] at this
    filter_upwards [mathieu_tongue_unstable hΩ (p := p) (K := {(a, σ)}) isCompact_singleton
      (fun q hq => by
        rw [mem_singleton_iff] at hq; subst hq
        exact ⟨hσ.le, by simp only; linarith⟩)] with ε hε
    exact hε (a, σ) rfl
  · have hb : c ^ 2 < b ^ 2 + σ ^ 2 := by
      rcases h with h | h
      · rcases le_or_gt 0 (c ^ 2 - σ ^ 2) with hd | hd
        · have := pow_lt_pow_left₀ h (Real.sqrt_nonneg _) two_ne_zero
          rw [sq_abs, Real.sq_sqrt hd] at this
          linarith
        · nlinarith [sq_nonneg b]
      · nlinarith [sq_nonneg b]
    filter_upwards [mathieu_tongue_damped hΩ (p := p) (K := {(a, σ)}) isCompact_singleton
      (fun q hq => by
        rw [mem_singleton_iff] at hq; subst hq
        exact ⟨hσ, by simp only; linarith⟩)] with ε hε
    exact hε (a, σ) rfl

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
