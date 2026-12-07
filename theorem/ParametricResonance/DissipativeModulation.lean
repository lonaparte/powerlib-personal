import theorem.ParametricResonance.NetworkOscillator
import theorem.ParametricResonance.PumpMetrics

/-! # Modulated dissipation: the cross terms of `K` and the failure of the Krein selection rule

For a Hamiltonian `A₀ = J H` with Krein-normalized left rows, a modulation `A₁ = J P̂` with
symmetric `P̂` has the Krein values of `K±` (`Krein.sumK_kreinLeft`, `Krein.diffK_kreinLeft`):
`K⁺` real nonnegative, `K⁻` real nonpositive, so the selection rule holds. Adding a modulation
`D̂` outside this form (a modulated dissipation) changes `K±` by explicit cross terms. For the
network oscillator with modulated stiffness `P` and damping `D` these terms have a closed form,
and they make `K` non-real exactly when stiffness and damping of the mode pair are both modulated.
A two-node example with one modulated diagonal damping element gives `0 < η < 1` for both
resonances and a difference tongue at every detuning, against the selection rule. For dissipation
inside `A₀ = (J − R) H` the true left eigenvectors are bordered inverses of the Krein rows, and
`K±` tend to the Krein values as `R → 0` and `D̂ → 0` at simple eigenvalues.

Model boundary.
* Generic part: any finite `ι`, `J` with `J² = −1` (real `J` for `K⁻`), symmetric `P̂`, any
  complex `D̂`; the rows are `Krein.kreinLeft J r` of the right eigenvectors `r` of a Hamiltonian
  `A₀ = J H`. Dissipation in `A₀` itself (`A₀ = (J − R)H`) is covered by a limit statement, not
  by a closed form: the true left rows `u` of `(J − R)H` are exact bordered inverses
  `u = k (A₀ − λ + r k)⁻¹` of any row `k` with `k r = 1` (`left_eq_bordered`), and they tend to
  the Krein rows as `R → 0` (`tendsto_kreinLeft`), so `K± → Krein value` for `R → 0`, `D̂ → 0`
  at simple eigenvalues `jΩ` of `J H` with `s ≠ 0` (`tendsto_sumK_diffK_dissipative`). No rate
  (`K± − Krein value = O(‖R‖ + ‖D̂‖)`) and no sign of `R` is used; for fixed `R ≠ 0` the
  deviation is the exact bordered expression, not an explicit cross term.
* Network part: `φ̈ + (D₀ + ε Re{D e^{jωt}}) φ̇ + (L + ε Re{P e^{jωt}}) φ = 0` with
  `A₁ = J diag(P, 0) − diag(0, D)` (`dampedMatrix`) at the modes `r = [v; jΩ v]` of the undamped
  `A₀` (`NetworkOscillator.modeVec`); the closed forms of `K±` need real symmetric `P`, `D` and
  real unit `v`. Statements are first-order slow-flow statements (`CombinationTongue`).
* Numerical evidence of the five-types document, not provable here: matching S±D
  `η = 0.992/0.053`; single-stage dVOC D±G `η = 0.31/0.61` (G−D easier than G+D, as in the
  report's 34.1% / 58.9%); `arg K` of all oscillatory pairs below 20 Hz spread over 0°–170°;
  dVOC D diagonal contributions `3.5|g|`; the experiment "zero `(v₁, v₁)` of `A₁`" (dVOC
  `arg K⁺`: −144° → +158°, `arg K⁻`: −104° → −27°; matching: at most 0.6°). The dVOC D mode is not
  a network oscillator; proved instead are the mechanism (cross terms of a modulated dissipation)
  and a two-node Hamiltonian counterexample.

Source: "五类 GFM + GFL 系统的参数振荡" (GFM_five_types_general_form, 2026-12-05) §2 conclusion 5
("Krein 选择定则不是通用的，组合共振必须逐对算 `η`"), conclusion 6 items 2–3 (modulated diagonal
damping elements of the dVOC D mode), §4 item 2, §5 step 3 ("不要预设差频不可达");
"网络振子参数共振的通用形式表述" (network_paper_general_form, 2026-12-05) §5 Remark item 2
("破坏选择定则的只有非保守部分"). The network model extends that of Chikmagalur & Bamieh,
arXiv:2406.11117v1, model (4)–(5) and eigenvectors (7), by a modulated damping.

Results.
* Cross terms, any modulation: `sumK_add`, `diffK_add` (`K±` of `A + B`: the two products and
  two cross terms); `pumpBar_kreinLeft_mul` (`lᴴ M v = rᴴ (J M) v/(j s)` for the Krein row and any
  `M`); `sumK_kreinLeft_add`, `diffK_kreinLeft_add` (`A₁ = J P̂ + D̂`: Krein value plus explicit
  cross terms, each with a factor `D̂`, so they vanish for `D̂ = 0`).
* Network oscillator: `dampedMatrix`; `pump_damped_modeVec`
  (`g_lm = (j/(2Ω_l)) v_lᴴ P v̄_m + (Ω_m/(2Ω_l)) v_lᴴ D v̄_m`,
  `h_lm = (j/(2Ω_l)) v_lᴴ P v_m − (Ω_m/(2Ω_l)) v_lᴴ D v_m`); `sumK_diffK_damped` (real data,
  `p = v_lᵀ P v_m`, `δ = v_lᵀ D v_m`: `K⁺ = (p² + Ω_lΩ_m δ² + j p δ (Ω_l − Ω_m))/(4Ω_lΩ_m)`,
  `K⁻ = (Ω_lΩ_m δ² − p² − j p δ (Ω_l + Ω_m))/(4Ω_lΩ_m)`); `efficiency_damped`
  (`0 < η(K⁺) < 1 ↔ p δ (Ω_l − Ω_m) ≠ 0`, `0 < η(K⁻) < 1 ↔ p δ (Ω_l + Ω_m) ≠ 0`).
* Dissipation inside `A₀`: `det_bordered_ne_zero` (`det(A − λ + r k) ≠ 0` at a simple
  eigenvalue with `k A = λ k`, `k r = 1`); `left_eq_bordered` (exact identity
  `u = k (A − λ + r k)⁻¹` for a left eigenvector with `u r = 1`); `tendsto_left_eig` (left
  eigenvectors normalized against `r(t) → r₀` converge to `k` when `A(t) → A₀`, `λ(t) → λ₀`);
  `tendsto_kreinLeft` (the limit at `A₀ = J H` is the Krein row);
  `tendsto_sumK_diffK_dissipative` (`A(t) = (J − R(t)) H`, `R → 0`, `A₁ = J P̂ + D̂(t)`,
  `D̂ → 0`: `K⁺ → |r_lᵀ P̄̂ r_m|²/(s_l s_m)`, `K⁻ → −|r_lᴴ P̂ r_m|²/(s_l s_m)`).
* `dissipative_counterexample` — Hamiltonian `A₀`, equal Krein signs, one node modulated in
  stiffness and damping: `K⁺ = (54 − 18j)/625`, `K⁻ = (18 − 54j)/625`, both `η ∈ (0, 1)`, and
  the undamped difference-type slow flow is unstable for every `ε ≠ 0` and every `Δ`.

Corrections.
* Conclusion 5 holds and is proved by `dissipative_counterexample` (and by the two
  counterexamples of `NetworkOscillator`). Precision: under (H1)–(H3) of the network document
  (Hamiltonian `A₀`, `A₁ = J P̂`, `P̂ᵀ = P̂`) the selection rule is a theorem
  (`Krein.sumK_kreinLeft`, `Krein.diffK_kreinLeft`, `Krein.selection_same_sign`); it fails only
  through a modulation outside `J P̂`, as §4 item 2 says.
* Conclusion 6 / §4 item 2 ("破坏选择定则的正是被调制的阻尼型对角元"): proved as an exact
  deviation formula (`sumK_kreinLeft_add`, `diffK_kreinLeft_add`). Precision: in the network
  oscillator a modulated damping alone keeps `K` real (`p = 0`: `K⁺ = K⁻ = δ²/4 ≥ 0`, a
  difference tongue but `η ∈ {0, 1}`, as in `NetworkOscillator.damping_counterexample`); a
  non-real `K` (`η ∉ {0, 1}`) needs the damping and the stiffness of the same mode pair both
  modulated (`efficiency_damped`). The source's attribution of `arg K` far from `0°`/`180°` to
  the damping elements is therefore exact only together with the conservative elements they
  interfere with. The exact deviation formula is for a Hamiltonian `A₀`; with dissipation
  `A₀ = (J − R)H` the selection rule is recovered only in the limit `R → 0`, `D̂ → 0`
  (`tendsto_sumK_diffK_dissipative`), so for a dissipative `A₀` a non-real `K` can come from `R`
  as well as from `D̂`. The dVOC D mode itself is numerical evidence.

Family and connection conclusions.
* No engineering model family and no connection: generic statements about the coefficients of
  a modulated Hamiltonian system and the network oscillator. The modulated diagonal entries of the
  dVOC core are `DVOCCore.modulation_eq` (`theorem/GridTiedConverter/GFM/DVOCPump.lean`).
-/

noncomputable section
namespace powerlib.ParametricResonance.DissipativeModulation

open Matrix Complex ComplexConjugate
open Combination (sumK diffK charFun efficiency)
open Element (pump pumpBar)
open Krein (kreinQ kreinLeft)
open NetworkOscillator (stateMatrix modMatrix modeVec)

variable {ι : Type*} [Fintype ι]

/-- `u A v` is additive in `A`. -/
@[tmio T, powerlib_foundation] private theorem pumpBar_add (A B : Matrix ι ι ℂ) (u v : ι → ℂ) :
    pumpBar (A + B) u v = pumpBar A u v + pumpBar B u v := by
  simp only [pumpBar, add_mulVec, dotProduct_add]

/-- `g = u A r̄` is `pumpBar` at `r̄`. -/
@[tmio T, powerlib_foundation] private theorem pump_eq (A : Matrix ι ι ℂ) (u r : ι → ℂ) :
    pump A u r = pumpBar A u (star r) := rfl

/-- `K⁺` of a sum of two modulations: the two products and the two cross terms. -/
@[tmio T, powerlib_foundation] theorem sumK_add (A B : Matrix ι ι ℂ) (ul rl um rm : ι → ℂ) :
    sumK (A + B) ul rl um rm = sumK A ul rl um rm +
      (pump A ul rm * conj (pump B um rl) + pump B ul rm * conj (pump A um rl)) +
      sumK B ul rl um rm := by
  simp only [sumK, pump_eq, pumpBar_add, map_add]
  ring

/-- `K⁻` of a sum of two modulations: the two products and the two cross terms. -/
@[tmio T, powerlib_foundation] theorem diffK_add (A B : Matrix ι ι ℂ) (ul rl um rm : ι → ℂ) :
    diffK (A + B) ul rl um rm = diffK A ul rl um rm +
      (pumpBar A ul rm * pumpBar (B.map conj) um rl +
        pumpBar B ul rm * pumpBar (A.map conj) um rl) +
      diffK B ul rl um rm := by
  rw [diffK, Matrix.map_add _ (map_add _), pumpBar_add, pumpBar_add, diffK, diffK]
  ring

/-- The Krein row against any modulation: `lᴴ M v = rᴴ (J M) v/(j s)`. -/
@[tmio T, powerlib_foundation] theorem pumpBar_kreinLeft_mul (J M : Matrix ι ι ℂ) (r v : ι → ℂ) :
    pumpBar M (kreinLeft J r) v = (I * kreinQ J r)⁻¹ * (star r ⬝ᵥ ((J * M) *ᵥ v)) := by
  rw [pumpBar, kreinLeft, smul_dotProduct, ← dotProduct_mulVec, mulVec_mulVec, smul_eq_mul]

/-- **Dissipative modulation, sum type.** For the Krein rows of a Hamiltonian `A₀ = J H`
(`J² = −1`) and `A₁ = J P̂ + D̂` with `P̂ᵀ = P̂`, `K⁺_lm` is the Krein value
`|r_lᵀ P̄̂ r_m|²/(s_l s_m)` plus the cross terms of `D̂`:
`a_lm conj(d_ml) + d_lm conj(a_ml) + d_lm conj(d_ml)` with `a_lm = −r_lᴴ P̂ r̄_m/(j s_l)`,
`d_lm = r_lᴴ J D̂ r̄_m/(j s_l)`; they vanish for `D̂ = 0`. -/
@[tmio T, powerlib_foundation] theorem sumK_kreinLeft_add [DecidableEq ι] {J P : Matrix ι ι ℂ}
    (hJJ : J * J = -1) (hP : Pᵀ = P) (D : Matrix ι ι ℂ) (rl rm : ι → ℂ) :
    sumK (J * P + D) (kreinLeft J rl) rl (kreinLeft J rm) rm =
      ((‖rl ⬝ᵥ (P.map conj *ᵥ rm)‖ ^ 2 / (kreinQ J rl * kreinQ J rm) : ℝ) : ℂ) +
      (-(I * kreinQ J rl)⁻¹ * (star rl ⬝ᵥ (P *ᵥ star rm)) *
          conj ((I * kreinQ J rm)⁻¹ * (star rm ⬝ᵥ ((J * D) *ᵥ star rl))) +
        (I * kreinQ J rl)⁻¹ * (star rl ⬝ᵥ ((J * D) *ᵥ star rm)) *
          conj (-(I * kreinQ J rm)⁻¹ * (star rm ⬝ᵥ (P *ᵥ star rl))) +
        (I * kreinQ J rl)⁻¹ * (star rl ⬝ᵥ ((J * D) *ᵥ star rm)) *
          conj ((I * kreinQ J rm)⁻¹ * (star rm ⬝ᵥ ((J * D) *ᵥ star rl)))) := by
  rw [sumK_add, Krein.sumK_kreinLeft hJJ hP, sumK]
  simp only [pump_eq, Krein.pumpBar_kreinLeft hJJ]
  simp only [pumpBar_kreinLeft_mul]
  ring

/-- **Dissipative modulation, difference type.** For the Krein rows of `A₀ = J H` (`J² = −1`,
`J` real) and `A₁ = J P̂ + D̂` with `P̂ᵀ = P̂`, `K⁻_lm` is the Krein value
`−|r_lᴴ P̂ r_m|²/(s_l s_m)` plus the cross terms of `D̂`:
`b_lm e_ml + e_lm b̃_ml + e_lm e_ml` with `b_lm = −r_lᴴ P̂ r_m/(j s_l)`,
`b̃_ml = −r_mᴴ P̄̂ r_l/(j s_m)`, `e_lm = r_lᴴ J D̂ r_m/(j s_l)`, `e_ml = r_mᴴ J D̄̂ r_l/(j s_m)`;
they vanish for `D̂ = 0`. -/
@[tmio T, powerlib_foundation] theorem diffK_kreinLeft_add [DecidableEq ι] {J P : Matrix ι ι ℂ}
    (hJJ : J * J = -1) (hJr : J.map conj = J) (hP : Pᵀ = P) (D : Matrix ι ι ℂ)
    (rl rm : ι → ℂ) :
    diffK (J * P + D) (kreinLeft J rl) rl (kreinLeft J rm) rm =
      ((-(‖star rl ⬝ᵥ (P *ᵥ rm)‖ ^ 2) / (kreinQ J rl * kreinQ J rm) : ℝ) : ℂ) +
      (-(I * kreinQ J rl)⁻¹ * (star rl ⬝ᵥ (P *ᵥ rm)) *
          ((I * kreinQ J rm)⁻¹ * (star rm ⬝ᵥ ((J * D.map conj) *ᵥ rl))) +
        (I * kreinQ J rl)⁻¹ * (star rl ⬝ᵥ ((J * D) *ᵥ rm)) *
          (-(I * kreinQ J rm)⁻¹ * (star rm ⬝ᵥ (P.map conj *ᵥ rl))) +
        (I * kreinQ J rl)⁻¹ * (star rl ⬝ᵥ ((J * D) *ᵥ rm)) *
          ((I * kreinQ J rm)⁻¹ * (star rm ⬝ᵥ ((J * D.map conj) *ᵥ rl)))) := by
  rw [diffK_add, Krein.diffK_kreinLeft hJJ hJr hP, diffK, Matrix.map_mul, hJr]
  simp only [Krein.pumpBar_kreinLeft hJJ]
  simp only [pumpBar_kreinLeft_mul]
  ring

/-! ## Dissipation inside `A₀`: the limit of the true left eigenvectors -/

section Limit

open Filter Topology

/-- **The rank-one bordered matrix of a simple eigenvalue is invertible.** If `k A = λ k`,
`k r = 1` and every eigenvector of `A` at `λ` is a multiple of `r`, then
`det(A − λ I + r k) ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem det_bordered_ne_zero [DecidableEq ι] {A : Matrix ι ι ℂ}
    {lam : ℂ} {r k : ι → ℂ} (hk : k ᵥ* A = lam • k) (hkr : k ⬝ᵥ r = 1)
    (hsimple : ∀ v, A *ᵥ v = lam • v → ∃ c : ℂ, v = c • r) :
    (A - lam • 1 + vecMulVec r k).det ≠ 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v, hv0, hv⟩
  have hMv : (A - lam • 1 + vecMulVec r k) *ᵥ v = A *ᵥ v - lam • v + (k ⬝ᵥ v) • r := by
    rw [add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec]
    simp
  have hkv : k ⬝ᵥ v = 0 := by
    have h := congrArg (k ⬝ᵥ ·) hMv
    simp only [hv, dotProduct_zero, dotProduct_add, dotProduct_sub, dotProduct_smul,
      dotProduct_mulVec, hk, smul_dotProduct, hkr, smul_eq_mul] at h
    linear_combination -h
  rw [hMv, hkv, zero_smul, add_zero, sub_eq_zero] at hv
  obtain ⟨c, rfl⟩ := hsimple v hv
  rw [dotProduct_smul, hkr, smul_eq_mul, mul_one] at hkv
  exact hv0 (by rw [hkv, zero_smul])

/-- **The true left eigenvector as a bordered inverse** (exact identity). If `u A = λ u` and
`u r = 1`, then `u (A − λ I + r k) = k` for every row `k`, so `u = k (A − λ I + r k)⁻¹`
whenever the bordered matrix is invertible. -/
@[tmio T, powerlib_foundation] theorem left_eq_bordered [DecidableEq ι] {A : Matrix ι ι ℂ}
    {lam : ℂ} {r u : ι → ℂ} (hu : u ᵥ* A = lam • u) (hur : u ⬝ᵥ r = 1) (k : ι → ℂ)
    (hdet : (A - lam • 1 + vecMulVec r k).det ≠ 0) :
    u = k ᵥ* (A - lam • 1 + vecMulVec r k)⁻¹ := by
  have huM : u ᵥ* (A - lam • 1 + vecMulVec r k) = k := by
    rw [vecMul_add, vecMul_sub, vecMul_smul, vecMul_one, hu, sub_self, zero_add,
      vecMul_vecMulVec, hur, one_smul]
  set M := A - lam • 1 + vecMulVec r k
  rw [← huM, vecMul_vecMul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), vecMul_one]

/-- **Left eigenvectors converge at a simple eigenvalue.** Let `A(t) → A₀`, `λ(t) → λ₀`,
`r(t) → r₀`, and let `u(t)` be left eigenvectors, `u(t) A(t) = λ(t) u(t)`, normalized by
`u(t) r(t) = 1`. If `k A₀ = λ₀ k`, `k r₀ = 1` and every eigenvector of `A₀` at `λ₀` is a
multiple of `r₀`, then `u(t) → k`. -/
@[tmio T, powerlib_foundation] theorem tendsto_left_eig [DecidableEq ι] {α : Type*}
    {l : Filter α} {A : α → Matrix ι ι ℂ} {A₀ : Matrix ι ι ℂ} {lam : α → ℂ} {lam₀ : ℂ}
    {r u : α → ι → ℂ} {r₀ k : ι → ℂ} (hA : Tendsto A l (𝓝 A₀))
    (hlam : Tendsto lam l (𝓝 lam₀)) (hr : Tendsto r l (𝓝 r₀))
    (hu : ∀ᶠ t in l, u t ᵥ* A t = lam t • u t ∧ u t ⬝ᵥ r t = 1)
    (hk : k ᵥ* A₀ = lam₀ • k) (hkr : k ⬝ᵥ r₀ = 1)
    (hsimple : ∀ v, A₀ *ᵥ v = lam₀ • v → ∃ c : ℂ, v = c • r₀) :
    Tendsto u l (𝓝 k) := by
  set M : α → Matrix ι ι ℂ := fun t => A t - lam t • 1 + vecMulVec (r t) k
  set M₀ := A₀ - lam₀ • (1 : Matrix ι ι ℂ) + vecMulVec r₀ k
  have hM : Tendsto M l (𝓝 M₀) :=
    (hA.sub (hlam.smul_const 1)).add
      (((continuous_id.matrix_vecMulVec continuous_const).tendsto r₀).comp hr)
  have h0 : M₀.det ≠ 0 := det_bordered_ne_zero hk hkr hsimple
  have hinv : Tendsto (fun t => (M t)⁻¹) l (𝓝 M₀⁻¹) :=
    (continuousAt_matrix_inv M₀ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h0)
      ).tendsto.comp hM
  have hdet : ∀ᶠ t in l, (M t).det ≠ 0 :=
    ((continuous_id.matrix_det.tendsto M₀).comp hM).eventually_ne h0
  have hlim : Tendsto (fun t => k ᵥ* (M t)⁻¹) l (𝓝 (k ᵥ* M₀⁻¹)) :=
    ((continuous_const.matrix_vecMul continuous_id).tendsto _).comp hinv
  rw [← left_eq_bordered hk hkr k h0] at hlim
  refine hlim.congr' ?_
  filter_upwards [hu, hdet] with t ht hdt
  exact (left_eq_bordered ht.1 ht.2 k hdt).symm

/-- The true left eigenvectors of `A(t) → J H` at a simple eigenvalue `jΩ` converge to the
Krein row `kreinLeft J r₀`. -/
@[tmio T, powerlib_foundation] theorem tendsto_kreinLeft [DecidableEq ι] {J H : Matrix ι ι ℂ}
    (hJ : Jᴴ = -J) (hJJ : J * J = -1) (hH : Hᴴ = H) {Ω : ℝ} {r₀ : ι → ℂ}
    (hr₀ : (J * H) *ᵥ r₀ = ((Ω : ℂ) * I) • r₀) (hs : kreinQ J r₀ ≠ 0)
    (hsimple : ∀ v, (J * H) *ᵥ v = ((Ω : ℂ) * I) • v → ∃ c : ℂ, v = c • r₀)
    {α : Type*} {l : Filter α} {A : α → Matrix ι ι ℂ} {lam : α → ℂ} {r u : α → ι → ℂ}
    (hA : Tendsto A l (𝓝 (J * H))) (hlam : Tendsto lam l (𝓝 ((Ω : ℂ) * I)))
    (hr : Tendsto r l (𝓝 r₀)) (hu : ∀ᶠ t in l, u t ᵥ* A t = lam t • u t ∧ u t ⬝ᵥ r t = 1) :
    Tendsto u l (𝓝 (kreinLeft J r₀)) :=
  tendsto_left_eig hA hlam hr hu (Krein.vecMul_kreinLeft hJ hJJ hH hr₀)
    (Krein.kreinLeft_dotProduct hJ hs) hsimple

/-- `K±` are continuous in the modulation and the four mode vectors. -/
@[tmio T, powerlib_foundation] private theorem tendsto_sumK_diffK {α : Type*} {l : Filter α}
    {B : α → Matrix ι ι ℂ} {B₀ : Matrix ι ι ℂ} {ul rl um rm : α → ι → ℂ}
    {ul₀ rl₀ um₀ rm₀ : ι → ℂ} (hB : Tendsto B l (𝓝 B₀)) (hul : Tendsto ul l (𝓝 ul₀))
    (hrl : Tendsto rl l (𝓝 rl₀)) (hum : Tendsto um l (𝓝 um₀)) (hrm : Tendsto rm l (𝓝 rm₀)) :
    Tendsto (fun t => sumK (B t) (ul t) (rl t) (um t) (rm t)) l
        (𝓝 (sumK B₀ ul₀ rl₀ um₀ rm₀)) ∧
      Tendsto (fun t => diffK (B t) (ul t) (rl t) (um t) (rm t)) l
        (𝓝 (diffK B₀ ul₀ rl₀ um₀ rm₀)) := by
  have hc : Continuous fun p : Matrix ι ι ℂ × (ι → ℂ) × (ι → ℂ) × (ι → ℂ) × (ι → ℂ) =>
      (sumK p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2,
        diffK p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
    simp only [sumK, diffK, pump, pumpBar]
    have hconj : Continuous fun p : Matrix ι ι ℂ × (ι → ℂ) × (ι → ℂ) × (ι → ℂ) × (ι → ℂ) =>
        p.1.map conj := continuous_fst.matrix_map continuous_conj
    fun_prop
  have h := (hc.tendsto (B₀, ul₀, rl₀, um₀, rm₀)).comp
    (hB.prodMk_nhds (hul.prodMk_nhds (hrl.prodMk_nhds (hum.prodMk_nhds hrm))))
  exact ⟨(continuous_fst.tendsto _).comp h, (continuous_snd.tendsto _).comp h⟩

/-- **Dissipation inside `A₀`: `K±` tend to the Krein values.** Let `A(t) = (J − R(t)) H` with
`R(t) → 0` (a dissipation `R ⪰ 0` is the case of interest, its sign is not used), the modulation
`A₁(t) = J P̂ + D̂(t)` with `P̂ᵀ = P̂` and `D̂(t) → 0`, and `jΩ_l`, `jΩ_m` simple eigenvalues of
`J H` with right eigenvectors `r_l⁰`, `r_m⁰` of nonzero Krein quantity. For left eigenvectors
`u(t)` of `A(t)` (eigenvalues `λ(t) → jΩ`) normalized by `u(t) r(t) = 1` against any vectors
`r(t) → r⁰`, `K⁺_lm` tends to `|r_lᵀ P̄̂ r_m|²/(s_l s_m)` and `K⁻_lm` (`J` real) to
`−|r_lᴴ P̂ r_m|²/(s_l s_m)`: the selection rule holds in the limit. -/
@[tmio T, powerlib_foundation] theorem tendsto_sumK_diffK_dissipative [DecidableEq ι]
    {J H P : Matrix ι ι ℂ} (hJ : Jᴴ = -J) (hJJ : J * J = -1) (hJr : J.map conj = J)
    (hH : Hᴴ = H) (hP : Pᵀ = P) {Ωl Ωm : ℝ} {rl₀ rm₀ : ι → ℂ}
    (hrl₀ : (J * H) *ᵥ rl₀ = ((Ωl : ℂ) * I) • rl₀) (hrm₀ : (J * H) *ᵥ rm₀ = ((Ωm : ℂ) * I) • rm₀)
    (hsl : kreinQ J rl₀ ≠ 0) (hsm : kreinQ J rm₀ ≠ 0)
    (hsimpl : ∀ v, (J * H) *ᵥ v = ((Ωl : ℂ) * I) • v → ∃ c : ℂ, v = c • rl₀)
    (hsimpm : ∀ v, (J * H) *ᵥ v = ((Ωm : ℂ) * I) • v → ∃ c : ℂ, v = c • rm₀)
    {α : Type*} {l : Filter α} {R D : α → Matrix ι ι ℂ} {laml lamm : α → ℂ}
    {rl rm ul um : α → ι → ℂ} (hR : Tendsto R l (𝓝 0)) (hD : Tendsto D l (𝓝 0))
    (hlaml : Tendsto laml l (𝓝 ((Ωl : ℂ) * I))) (hlamm : Tendsto lamm l (𝓝 ((Ωm : ℂ) * I)))
    (hrl : Tendsto rl l (𝓝 rl₀)) (hrm : Tendsto rm l (𝓝 rm₀))
    (hul : ∀ᶠ t in l, ul t ᵥ* ((J - R t) * H) = laml t • ul t ∧ ul t ⬝ᵥ rl t = 1)
    (hum : ∀ᶠ t in l, um t ᵥ* ((J - R t) * H) = lamm t • um t ∧ um t ⬝ᵥ rm t = 1) :
    Tendsto (fun t => sumK (J * P + D t) (ul t) (rl t) (um t) (rm t)) l
        (𝓝 ((‖rl₀ ⬝ᵥ (P.map conj *ᵥ rm₀)‖ ^ 2 / (kreinQ J rl₀ * kreinQ J rm₀) : ℝ) : ℂ)) ∧
      Tendsto (fun t => diffK (J * P + D t) (ul t) (rl t) (um t) (rm t)) l
        (𝓝 ((-(‖star rl₀ ⬝ᵥ (P *ᵥ rm₀)‖ ^ 2) / (kreinQ J rl₀ * kreinQ J rm₀) : ℝ) : ℂ)) := by
  have hA : Tendsto (fun t => (J - R t) * H) l (𝓝 (J * H)) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hR).mul_const H
  have hB : Tendsto (fun t => J * P + D t) l (𝓝 (J * P)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hD
  obtain ⟨h1, h2⟩ := tendsto_sumK_diffK hB
    (tendsto_kreinLeft hJ hJJ hH hrl₀ hsl hsimpl hA hlaml hrl hul) hrl
    (tendsto_kreinLeft hJ hJJ hH hrm₀ hsm hsimpm hA hlamm hrm hum) hrm
  rw [Krein.sumK_kreinLeft hJJ hP] at h1
  rw [Krein.diffK_kreinLeft hJJ hJr hP] at h2
  exact ⟨h1, h2⟩

end Limit

/-! ## The network oscillator with modulated stiffness and damping -/

section Network

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The modulation of `φ̈ + (D₀ + ε Re{D e^{jωt}}) φ̇ + (L + ε Re{P e^{jωt}}) φ = 0`:
`A₁ = J diag(P, 0) − diag(0, D)` (stiffness and damping modulated together). -/
def dampedMatrix (P D : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  modMatrix P + fromBlocks 0 0 0 (-D)

omit [Fintype n] in
/-- `−J = [[0, I], [−I, 0]]`. -/
@[tmio T, powerlib_foundation] private theorem negJ_eq' (R : Type*) [CommRing R] :
    -J n R = fromBlocks 0 1 (-1) 0 := by
  simp [J, fromBlocks_neg]

/-- The modulated damping `−diag(0, D)` is `J [[0, D], [0, 0]]` (a non-symmetric `P̂`). -/
@[tmio T, powerlib_foundation] private theorem damping_eq (D : Matrix n n ℂ) :
    (fromBlocks 0 0 0 (-D) : Matrix (n ⊕ n) (n ⊕ n) ℂ) = -J n ℂ * fromBlocks 0 D 0 0 := by
  rw [negJ_eq', fromBlocks_multiply]
  simp

/-- The damping part of a coefficient of the network modes: `lᴴ (−diag(0, D)) [x; y] =
(j/(2Ω)) vᴴ D y`. -/
@[tmio T, powerlib_foundation] private theorem pumpBar_damping {Ω : ℝ} {v : n → ℂ}
    (hv : star v ⬝ᵥ v = 1) (D : Matrix n n ℂ) (x y : n → ℂ) :
    pumpBar (fromBlocks 0 0 0 (-D)) (kreinLeft (-J n ℂ) (modeVec Ω v)) (Sum.elim x y) =
      I / (2 * Ω) * (star v ⬝ᵥ (D *ᵥ y)) := by
  have hJJ : -J n ℂ * -J n ℂ = -1 := by rw [neg_mul_neg, J_squared]
  rw [damping_eq, Krein.pumpBar_kreinLeft hJJ, NetworkOscillator.kreinQ_modeVec Ω hv,
    fromBlocks_mulVec, modeVec, Function.star_sumElim, sumElim_dotProduct_sumElim]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, dotProduct_zero, Sum.elim_comp_inr]
  rw [mul_inv, Complex.inv_I]
  push_cast
  ring

/-- **Modulated stiffness and damping of the network oscillator.** For
`φ̈ + (D₀ + ε Re{D e^{jωt}}) φ̇ + (L + ε Re{P e^{jωt}}) φ = 0`, `A₁ = J diag(P, 0) − diag(0, D)`,
and the modes `r = [v; jΩ v]` (`‖v‖ = 1`) of the undamped `A₀`:
`g_lm = (j/(2Ω_l)) v_lᴴ P v̄_m + (Ω_m/(2Ω_l)) v_lᴴ D v̄_m` and
`h_lm = (j/(2Ω_l)) v_lᴴ P v_m − (Ω_m/(2Ω_l)) v_lᴴ D v_m`; the damping adds the second terms to the
closed forms of `NetworkOscillator.pump_modeVec`. -/
@[tmio T, powerlib_foundation] theorem pump_damped_modeVec {Ωl : ℝ} {vl : n → ℂ}
    (hvl : star vl ⬝ᵥ vl = 1) (P D : Matrix n n ℂ) (Ωm : ℝ) (vm : n → ℂ) :
    pump (dampedMatrix P D) (kreinLeft (-J n ℂ) (modeVec Ωl vl)) (modeVec Ωm vm) =
        I / (2 * Ωl) * (star vl ⬝ᵥ (P *ᵥ star vm)) +
          Ωm / (2 * Ωl) * (star vl ⬝ᵥ (D *ᵥ star vm)) ∧
      pumpBar (dampedMatrix P D) (kreinLeft (-J n ℂ) (modeVec Ωl vl)) (modeVec Ωm vm) =
        I / (2 * Ωl) * (star vl ⬝ᵥ (P *ᵥ vm)) - Ωm / (2 * Ωl) * (star vl ⬝ᵥ (D *ᵥ vm)) := by
  have hstar : star (modeVec Ωm vm) = Sum.elim (star vm) ((-(Ωm : ℂ) * I) • star vm) := by
    rw [modeVec, Function.star_sumElim, star_smul]
    congr 1
    simp
  refine ⟨?_, ?_⟩
  · rw [dampedMatrix, pump_eq, pumpBar_add, ← pump_eq,
      (NetworkOscillator.pump_modeVec hvl P Ωm vm).1, hstar, pumpBar_damping hvl, mulVec_smul,
      dotProduct_smul, smul_eq_mul]
    linear_combination (-(Ωm / (2 * Ωl) * (star vl ⬝ᵥ (D *ᵥ star vm)))) * I_sq
  · rw [dampedMatrix, pumpBar_add, (NetworkOscillator.pump_modeVec hvl P Ωm vm).2,
      show modeVec Ωm vm = Sum.elim vm (((Ωm : ℂ) * I) • vm) from rfl,
      pumpBar_damping hvl, mulVec_smul, dotProduct_smul, smul_eq_mul]
    linear_combination (Ωm / (2 * Ωl) * (star vl ⬝ᵥ (D *ᵥ vm))) * I_sq

omit [Fintype n] [DecidableEq n] in
/-- A real vector is fixed by `star`. -/
@[tmio T, powerlib_foundation] private theorem star_ofReal_comp (x : n → ℝ) :
    star (ofReal ∘ x) = ofReal ∘ x := by
  funext i
  simp

omit [DecidableEq n] in
/-- The complexified real form `xᵀ M y`. -/
@[tmio T, powerlib_foundation] private theorem ofReal_form (M : Matrix n n ℝ) (x y : n → ℝ) :
    (ofReal ∘ x) ⬝ᵥ (Linear.complexify M *ᵥ (ofReal ∘ y)) = ((x ⬝ᵥ (M *ᵥ y) : ℝ) : ℂ) := by
  rw [show ((x ⬝ᵥ (M *ᵥ y) : ℝ) : ℂ) = ofRealHom (x ⬝ᵥ (M *ᵥ y)) from rfl,
    RingHom.map_dotProduct]
  congr 1
  funext i
  exact (RingHom.map_mulVec ofRealHom M y i).symm

omit [DecidableEq n] in
/-- A real unit vector is a complex unit vector. -/
@[tmio T, powerlib_foundation] private theorem star_ofReal_dot {x : n → ℝ} (hx : x ⬝ᵥ x = 1) :
    star (ofReal ∘ x) ⬝ᵥ (ofReal ∘ x) = 1 := by
  rw [star_ofReal_comp, show (ofReal ∘ x) ⬝ᵥ (ofReal ∘ x) = ofRealHom (x ⬝ᵥ x) from
    (RingHom.map_dotProduct ofRealHom x x).symm, hx, map_one]

/-- Real data are conjugation-invariant. -/
@[tmio T, powerlib_foundation] private theorem dampedMatrix_map_conj (P D : Matrix n n ℝ) :
    (dampedMatrix (Linear.complexify P) (Linear.complexify D)).map conj =
      dampedMatrix (Linear.complexify P) (Linear.complexify D) := by
  ext (i | i) (j | j) <;> simp [dampedMatrix, modMatrix, J, Linear.complexify, fromBlocks_neg,
    fromBlocks_multiply]

/-- **Real closed form with modulated damping.** For real symmetric `P`, `D`, real unit modes
`v_l`, `v_m` (`Ω_l, Ω_m ≠ 0`), `p = v_lᵀ P v_m` and `δ = v_lᵀ D v_m`:
`K⁺_lm = (p² + Ω_lΩ_m δ² + j p δ (Ω_l − Ω_m))/(4Ω_lΩ_m)` and
`K⁻_lm = (Ω_lΩ_m δ² − p² − j p δ (Ω_l + Ω_m))/(4Ω_lΩ_m)`. The stiffness-only value
`p²/(4Ω_lΩ_m)` (`NetworkOscillator.sumK_modeVec`) gains the damping term `δ²/4` and the
imaginary cross term `j p δ (Ω_l ∓ Ω_m)/(4Ω_lΩ_m)`, which vanishes iff `p δ = 0` (for `K⁺` also
when `Ω_l = Ω_m`). -/
@[tmio T, powerlib_foundation] theorem sumK_diffK_damped {P D : Matrix n n ℝ} (hP : Pᵀ = P)
    (hD : Dᵀ = D) {Ωl Ωm : ℝ} (hΩl : Ωl ≠ 0) (hΩm : Ωm ≠ 0) {xl xm : n → ℝ}
    (hxl : xl ⬝ᵥ xl = 1) (hxm : xm ⬝ᵥ xm = 1) {p δ : ℝ} (hp : xl ⬝ᵥ (P *ᵥ xm) = p)
    (hδ : xl ⬝ᵥ (D *ᵥ xm) = δ) :
    sumK (dampedMatrix (Linear.complexify P) (Linear.complexify D))
        (kreinLeft (-J n ℂ) (modeVec Ωl (ofReal ∘ xl))) (modeVec Ωl (ofReal ∘ xl))
        (kreinLeft (-J n ℂ) (modeVec Ωm (ofReal ∘ xm))) (modeVec Ωm (ofReal ∘ xm)) =
        (p ^ 2 + Ωl * Ωm * δ ^ 2 + p * δ * (Ωl - Ωm) * I) / (4 * Ωl * Ωm) ∧
      diffK (dampedMatrix (Linear.complexify P) (Linear.complexify D))
        (kreinLeft (-J n ℂ) (modeVec Ωl (ofReal ∘ xl))) (modeVec Ωl (ofReal ∘ xl))
        (kreinLeft (-J n ℂ) (modeVec Ωm (ofReal ∘ xm))) (modeVec Ωm (ofReal ∘ xm)) =
        (Ωl * Ωm * δ ^ 2 - p ^ 2 - p * δ * (Ωl + Ωm) * I) / (4 * Ωl * Ωm) := by
  have hl := pump_damped_modeVec (Ωl := Ωl) (star_ofReal_dot hxl) (Linear.complexify P)
    (Linear.complexify D) Ωm (ofReal ∘ xm)
  have hm := pump_damped_modeVec (Ωl := Ωm) (star_ofReal_dot hxm) (Linear.complexify P)
    (Linear.complexify D) Ωl (ofReal ∘ xl)
  simp only [star_ofReal_comp, ofReal_form,
    (show P.IsSymm from hP).dotProduct_mulVec_comm (x := xm) (y := xl),
    (show D.IsSymm from hD).dotProduct_mulVec_comm (x := xm) (y := xl), hp, hδ] at hl hm
  have hΩl' : (Ωl : ℂ) ≠ 0 := ofReal_ne_zero.mpr hΩl
  have hΩm' : (Ωm : ℂ) ≠ 0 := ofReal_ne_zero.mpr hΩm
  refine ⟨?_, ?_⟩
  · rw [sumK, hl.1, hm.1]
    simp only [map_add, map_mul, map_div₀, conj_I, conj_ofReal, map_ofNat]
    field_simp
    linear_combination (-(4 * (p : ℂ) ^ 2)) * I_sq
  · rw [diffK, dampedMatrix_map_conj, hl.2, hm.2]
    field_simp
    linear_combination (4 * (p : ℂ) ^ 2) * I_sq

/-- The imaginary part of `(a + b j)/c` for real `a`, `b`, `c`. -/
@[tmio T, powerlib_foundation] private theorem im_cast (a b c : ℝ) :
    (((a : ℂ) + b * I) / c).im = b / c := by
  rw [Complex.div_ofReal_im]
  simp

/-- **When the Krein rule fails, real data.** Under the hypotheses of `sumK_diffK_damped`,
`0 < η(K⁺) < 1` iff `p δ (Ω_l − Ω_m) ≠ 0`, and `0 < η(K⁻) < 1` iff `p δ (Ω_l + Ω_m) ≠ 0`: `K` is
non-real exactly when the stiffness and the damping of the mode pair are both modulated
(`p ≠ 0`, `δ ≠ 0`); either one alone keeps `K` real. -/
@[tmio T, powerlib_foundation] theorem efficiency_damped {P D : Matrix n n ℝ} (hP : Pᵀ = P)
    (hD : Dᵀ = D) {Ωl Ωm : ℝ} (hΩl : Ωl ≠ 0) (hΩm : Ωm ≠ 0) {xl xm : n → ℝ}
    (hxl : xl ⬝ᵥ xl = 1) (hxm : xm ⬝ᵥ xm = 1) {p δ : ℝ} (hp : xl ⬝ᵥ (P *ᵥ xm) = p)
    (hδ : xl ⬝ᵥ (D *ᵥ xm) = δ) :
    (efficiency (sumK (dampedMatrix (Linear.complexify P) (Linear.complexify D))
        (kreinLeft (-J n ℂ) (modeVec Ωl (ofReal ∘ xl))) (modeVec Ωl (ofReal ∘ xl))
        (kreinLeft (-J n ℂ) (modeVec Ωm (ofReal ∘ xm))) (modeVec Ωm (ofReal ∘ xm))) ∈
        Set.Ioo 0 1 ↔ p * δ * (Ωl - Ωm) ≠ 0) ∧
      (efficiency (diffK (dampedMatrix (Linear.complexify P) (Linear.complexify D))
        (kreinLeft (-J n ℂ) (modeVec Ωl (ofReal ∘ xl))) (modeVec Ωl (ofReal ∘ xl))
        (kreinLeft (-J n ℂ) (modeVec Ωm (ofReal ∘ xm))) (modeVec Ωm (ofReal ∘ xm))) ∈
        Set.Ioo 0 1 ↔ p * δ * (Ωl + Ωm) ≠ 0) := by
  obtain ⟨hK, hK'⟩ := sumK_diffK_damped hP hD hΩl hΩm hxl hxm hp hδ
  have h4 : 4 * Ωl * Ωm ≠ 0 := mul_ne_zero (mul_ne_zero four_ne_zero hΩl) hΩm
  rw [PumpMetrics.efficiency_mem_Ioo_iff, PumpMetrics.efficiency_mem_Ioo_iff, hK, hK',
    show ((p : ℂ) ^ 2 + Ωl * Ωm * δ ^ 2 + p * δ * (Ωl - Ωm) * I) / (4 * Ωl * Ωm) =
      (((p ^ 2 + Ωl * Ωm * δ ^ 2 : ℝ) : ℂ) + ((p * δ * (Ωl - Ωm) : ℝ) : ℂ) * I) /
        ((4 * Ωl * Ωm : ℝ) : ℂ) by push_cast; ring,
    show ((Ωl : ℂ) * Ωm * δ ^ 2 - p ^ 2 - p * δ * (Ωl + Ωm) * I) / (4 * Ωl * Ωm) =
      (((Ωl * Ωm * δ ^ 2 - p ^ 2 : ℝ) : ℂ) + ((-(p * δ * (Ωl + Ωm)) : ℝ) : ℂ) * I) /
        ((4 * Ωl * Ωm : ℝ) : ℂ) by push_cast; ring,
    im_cast, im_cast, div_ne_zero_iff, div_ne_zero_iff, and_iff_left h4, and_iff_left h4,
    neg_ne_zero]
  exact ⟨Iff.rfl, Iff.rfl⟩

end Network

/-! ## Counterexample: one node with modulated stiffness and damping -/

section Example

/-- The network `L` with modes `Ω = 1, 2`, `v₁ = (3, 4)/5`, `v₂ = (4, −3)/5`. -/
local notation "𝐋" => (!![73 / 25, -36 / 25; -36 / 25, 52 / 25] : Matrix (Fin 2) (Fin 2) ℝ)
local notation "𝐫₁" => modeVec 1 (ofReal ∘ ![3 / 5, 4 / 5])
local notation "𝐫₂" => modeVec 2 (ofReal ∘ ![4 / 5, -3 / 5])
local notation "𝐥₁" => kreinLeft (-J (Fin 2) ℂ) 𝐫₁
local notation "𝐥₂" => kreinLeft (-J (Fin 2) ℂ) 𝐫₂
local notation "𝐀₁" =>
  dampedMatrix (Linear.complexify !![1, 0; 0, 0]) (Linear.complexify !![(1 : ℝ), 0; 0, 0])

/-- **Counterexample: a modulated diagonal damping element makes `K` non-real.** The Hamiltonian
`A₀ = J diag(L, I)`, `L = [[73, −36], [−36, 52]]/25` (modes `Ω = 1, 2`, `v₁ = (3, 4)/5`,
`v₂ = (4, −3)/5`, normalized left eigenvectors, equal Krein signs `s = 2, 4`), with node `0`
modulated in stiffness and damping in phase,
`φ̈ + ε cos(ωt) e₀e₀ᵀ φ̇ + (L + ε cos(ωt) e₀e₀ᵀ) φ = 0` (`P = D = e₀e₀ᵀ`):
`K⁺_12 = (54 − 18j)/625` and `K⁻_12 = (18 − 54j)/625`, both efficiencies lie strictly between
`0` and `1`, and the undamped difference-type slow flow is unstable for every `ε ≠ 0` and every
detuning. By `sumK_diffK_damped` with `δ = 0` (stiffness only) `K⁺ = 18/625 = −K⁻` (the Krein
rule), with `p = 0` (damping only) `K⁺ = K⁻ = 36/625`. -/
@[tmio T, powerlib_foundation] theorem dissipative_counterexample :
    (stateMatrix 𝐋 0)ᵀ * -J (Fin 2) ℝ + -J (Fin 2) ℝ * stateMatrix 𝐋 0 = 0 ∧
      Linear.complexify (stateMatrix 𝐋 0) *ᵥ 𝐫₁ = (((1 : ℝ) : ℂ) * I) • 𝐫₁ ∧
      Linear.complexify (stateMatrix 𝐋 0) *ᵥ 𝐫₂ = (((2 : ℝ) : ℂ) * I) • 𝐫₂ ∧
      𝐥₁ ᵥ* Linear.complexify (stateMatrix 𝐋 0) = (((1 : ℝ) : ℂ) * I) • 𝐥₁ ∧
      𝐥₂ ᵥ* Linear.complexify (stateMatrix 𝐋 0) = (((2 : ℝ) : ℂ) * I) • 𝐥₂ ∧
      𝐥₁ ⬝ᵥ 𝐫₁ = 1 ∧ 𝐥₂ ⬝ᵥ 𝐫₂ = 1 ∧ kreinQ (-J (Fin 2) ℂ) 𝐫₁ = 2 ∧
      kreinQ (-J (Fin 2) ℂ) 𝐫₂ = 4 ∧
      sumK 𝐀₁ 𝐥₁ 𝐫₁ 𝐥₂ 𝐫₂ = (54 - 18 * I) / 625 ∧ diffK 𝐀₁ 𝐥₁ 𝐫₁ 𝐥₂ 𝐫₂ = (18 - 54 * I) / 625 ∧
      efficiency (sumK 𝐀₁ 𝐥₁ 𝐫₁ 𝐥₂ 𝐫₂) ∈ Set.Ioo 0 1 ∧
      efficiency (diffK 𝐀₁ 𝐥₁ 𝐫₁ 𝐥₂ 𝐫₂) ∈ Set.Ioo 0 1 ∧
      ∀ ε : ℝ, ε ≠ 0 → ∀ Δ : ℝ,
        ∃ μ, charFun 0 0 Δ (((ε ^ 2 / 4 : ℝ) : ℂ) * diffK 𝐀₁ 𝐥₁ 𝐫₁ 𝐥₂ 𝐫₂) μ = 0 ∧ 0 < μ.re := by
  have hL : 𝐋ᵀ = 𝐋 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hE : (!![(1 : ℝ), 0; 0, 0])ᵀ = !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hx1 : ![(3 / 5 : ℝ), 4 / 5] ⬝ᵥ ![3 / 5, 4 / 5] = 1 := by
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  have hx2 : ![(4 / 5 : ℝ), -3 / 5] ⬝ᵥ ![4 / 5, -3 / 5] = 1 := by
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  have hL1 : Linear.complexify 𝐋 *ᵥ (ofReal ∘ ![3 / 5, 4 / 5]) =
      ((1 : ℝ) : ℂ) ^ 2 • (ofReal ∘ ![(3 / 5 : ℝ), 4 / 5]) := by
    ext i
    fin_cases i <;> simp [Linear.complexify, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hL2 : Linear.complexify 𝐋 *ᵥ (ofReal ∘ ![4 / 5, -3 / 5]) =
      ((2 : ℝ) : ℂ) ^ 2 • (ofReal ∘ ![(4 / 5 : ℝ), -3 / 5]) := by
    ext i
    fin_cases i <;> simp [Linear.complexify, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  obtain ⟨hl1, hn1, -⟩ := NetworkOscillator.kreinLeft_modeVec hL (star_ofReal_dot hx1) hL1 1
    (ofReal ∘ ![3 / 5, 4 / 5])
  obtain ⟨hl2, hn2, -⟩ := NetworkOscillator.kreinLeft_modeVec hL (star_ofReal_dot hx2) hL2 2
    (ofReal ∘ ![4 / 5, -3 / 5])
  have hp : ![(3 / 5 : ℝ), 4 / 5] ⬝ᵥ (!![1, 0; 0, 0] *ᵥ ![4 / 5, -3 / 5]) = 12 / 25 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    norm_num
  obtain ⟨hK, hD⟩ := sumK_diffK_damped hE hE one_ne_zero two_ne_zero hx1 hx2 hp hp
  have hKv : sumK 𝐀₁ 𝐥₁ 𝐫₁ 𝐥₂ 𝐫₂ = (54 - 18 * I) / 625 := by
    rw [hK]
    push_cast
    ring
  have hDv : diffK 𝐀₁ 𝐥₁ 𝐫₁ 𝐥₂ 𝐫₂ = (18 - 54 * I) / 625 := by
    rw [hD]
    push_cast
    ring
  have hDi : (diffK 𝐀₁ 𝐥₁ 𝐫₁ 𝐥₂ 𝐫₂).im ≠ 0 := by
    rw [hDv]
    norm_num
  refine ⟨(NetworkOscillator.stateMatrix_hamiltonian hL (P := 0) (by simp)).1,
    NetworkOscillator.stateMatrix_mulVec_modeVec hL1,
    NetworkOscillator.stateMatrix_mulVec_modeVec hL2, hl1, hl2, ?_, ?_, ?_, ?_, hKv, hDv, ?_,
    (PumpMetrics.efficiency_mem_Ioo_iff _).mpr hDi,
    fun ε hε Δ => Combination.undamped_unstable_of_im_ne_zero hε hDi Δ⟩
  · rw [hn1, star_ofReal_dot hx1]
    norm_num
  · rw [hn2, star_ofReal_dot hx2]
    norm_num
  · rw [NetworkOscillator.kreinQ_modeVec 1 (star_ofReal_dot hx1)]
    norm_num
  · rw [NetworkOscillator.kreinQ_modeVec 2 (star_ofReal_dot hx2)]
    norm_num
  · rw [PumpMetrics.efficiency_mem_Ioo_iff, hKv]
    norm_num

end Example

end powerlib.ParametricResonance.DissipativeModulation
