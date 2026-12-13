import theorem.ParametricResonance.BlockDecoupling
import theorem.ParametricResonance.PortDisturbance
import theorem.Periodic.MeanTrace

/-! # The tongue multiplier is real and below `−1`

The first-order averaging chain (`BlockAveraging.averagingN_unstable`,
`BlockAveraging.physical_unstable`, `ForcedOrbit.orbit_floquet_unstable`,
`ForcedOrbit.smooth_orbit_floquet_unstable_vec`, `PortDisturbance.orbit_phasor_port_unstable`)
proves Floquet instability inside the 2:1 tongue, `|λ₁| < |g/2|`: some multiplier has modulus
`> 1`. The proof passes through an odd power of the monodromy (`BlockAveraging.block_unstable_spec`,
needed because `ρ(e^{TA_s}) < 1` does not give a contracting basis,
`StableBlockNorm.no_contracting_basis`), so neither the reality nor the sign of that multiplier
was stated. This file proves that the unstable multiplier is real and below `−1`, with a real
eigenvector, at every level of the chain.

The argument is a decoupling, not a continuity argument on the whole spectrum. For a block
monodromy `Φ = [[P, Q], [R, S]]` with `P = −(I + εT M_s) + O(ε²)`, `Q, R = O(ε)`, `S = E + O(ε)`,
`ρ(E) < 1`, the Riccati equation `S X − X P = R − X Q X` has a solution `X = O(ε)`
(`BlockDecoupling.riccati_eventually`) and `σ(Φ) = σ(P − Q X) ∪ σ(S + X Q)`
(`BlockDecoupling.spectrum_decoupled`). The critical block `P − Q X = −(I + εT M_s) + O(ε²)` is a
real `2 × 2` matrix; inside the tongue `det M_s < 0`, and its characteristic polynomial changes sign
on `(−∞, −1)` (`BlockAveraging.block_unstable` with an empty stable block): it has a real root
`μ < −1`. A real root of the characteristic polynomial of a real matrix has a real eigenvector
(`Periodic.exists_real_eigvec`).

Scope.
* Generic: real block matrices on `Fin 2 ⊕ Y` (`Y` finite) with the operator `L∞` norm,
  `ρ(E) < 1` for the complexified `E`, `T > 0`, `det M_s < 0`; statements for all sufficiently
  small `ε > 0` with existential constants.
* The cores, physical coordinates, forced orbits (level L1), the forced orbits of a `C³` field
  (level L0, vector and scalar drive) and the grid-synchronized port models: the hypotheses of the
  corresponding instability theorems, unchanged. At the orbit levels the variational matrix along
  every small periodic solution is also shown continuous (it is `physJ` with a continuous
  remainder) and, for a smooth field, periodic: the premises of
  `CombinationSignature.tongue_signature`.
* Generic mathematics; no model family.

Source: the open item of `theorem/PowerSystem/ForcedOscillation/ConverterSignature.lean` (Model
boundary: "the existence of a real multiplier `μ ≤ −1` with a real eigenvector for these
variational systems" was a hypothesis) and of the wave-12 report D10; the decoupling of a block
operator matrix by a Riccati equation (Stewart–Sun, *Matrix Perturbation Theory*, Ch. V, §2;
Kato, *Perturbation Theory for Linear Operators*, Ch. II); Yakubovich–Starzhinskii, *Linear
Differential Equations with Periodic Coefficients*, Ch. VI (real multipliers on the boundary of
the first instability region); `BlockAveraging.block_unstable`,
`BlockDecoupling.riccati_eventually`,
`BlockDecoupling.spectrum_decoupled`, `BlockAveraging.mem_spectrum_of_det`.

Results.
* `block_unstable_real` — the block monodromy has a real eigenvalue `μ < −1` (under `ρ(E) < 1`;
  `BlockAveraging.block_unstable` needed `‖S‖ < 1`).
* `averagingN_real_multiplier`, `physical_real_multiplier` — the `n`-state core and physical
  coordinates.
* `orbit_real_multiplier` — the forced orbit (L1): continuity of the variational matrix and a real
  multiplier `μ < −1` with a real eigenvector.
* `smooth_orbit_real_multiplier_vec`, `smooth_orbit_real_multiplier` — the forced orbit of a `C³`
  field (L0), vector and scalar drive; the variational matrix is also periodic.
* `orbit_phasor_port_real_multiplier` — every grid-synchronized model and every chart.
* The conclusions of the orbit levels are the premises of `CombinationSignature.tongue_signature`
  (continuity, periodicity, a real multiplier `μ ≤ −1` with a real eigenvector).

Corrections.
* The docstring of `BlockAveraging.averagingN_unstable` announces "a real Floquet multiplier below
  `−1`"; its statement gives only a multiplier of modulus `> 1`. The real multiplier is
  `averagingN_real_multiplier`.

Family and connection conclusions.
None: static evidence on linear periodic systems and periodically forced ODEs (Floquet
multipliers).
-/

noncomputable section
namespace powerlib.ParametricResonance.TongueRealMultiplier

open Complex Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Transform (complexSymm)
open TwoToOne (modReal left right)
open BlockAveraging (expS fullN shiftRe shiftIm physJ physLeft physRight)
open ForcedOrbit (matX smJV smJ smDx smMwV smA1 DxC harm ofv smNV_rhs)

/-! ## Block matrices -/

section Block

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The tongue multiplier of a block monodromy is real and below `−1`.** Let
`P = −(I + εT M_s) + O(ε²)`, `Q, R = O(ε)`, `S = E + O(ε)` (constant `C`), `T > 0`, `ρ(E) < 1` and
`det M_s < 0`. For all small `ε > 0` the complexified `[[P, Q], [R, S]]` has a real eigenvalue
`μ < −1`. (Riccati decoupling `σ(Φ) = σ(P − Q X) ∪ σ(S + X Q)` with `X = O(ε)`, and
`BlockAveraging.block_unstable` for the real `2 × 2` block `P − Q X`.) -/
@[tmio T, powerlib_foundation] theorem block_unstable_real {T : ℝ} (hT : 0 < T)
    {Ms : Matrix (Fin 2) (Fin 2) ℝ} (hdet : Ms.det < 0) {E : Matrix Y Y ℝ}
    (hρ : spectralRadius ℂ (E.map (algebraMap ℝ ℂ)) < 1) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 2) Y ℝ)
      (R : Matrix Y (Fin 2) ℝ) (S : Matrix Y Y ℝ),
      ‖P + 1 + (ε * T) • Ms‖ ≤ C * ε ^ 2 → ‖Q‖ ≤ C * ε → ‖R‖ ≤ C * ε → ‖S - E‖ ≤ C * ε →
      ∃ μ : ℝ, μ < -1 ∧ (μ : ℂ) ∈ spectrum ℂ ((fromBlocks P Q R S).map (algebraMap ℝ ℂ)) := by
  obtain ⟨κ, ε₀, hκ, hε₀, -, hric⟩ := BlockDecoupling.riccati_eventually (Z := Fin 2) hρ
    (a := T * ‖Ms‖ + C) (q := C) (b := C) (s := C) (by positivity) hC hC hC
  have hbu := BlockAveraging.block_unstable (Y := Fin 0) hT hdet
    (C := C + 2 * κ * C * C) (q := 0) (by positivity) zero_lt_one
  filter_upwards [hbu, Ioo_mem_nhdsGT (lt_min one_pos hε₀)] with ε hε ⟨hε0, hε1⟩
  intro P Q R S hP hQ hR hS
  have hε1' : ε ≤ 1 := hε1.le.trans (min_le_left _ _)
  have hεε₀ : ε ≤ ε₀ := hε1.le.trans (min_le_right _ _)
  have hMs : ‖(ε * T) • Ms‖ = ε * T * ‖Ms‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hP1 : ‖P + 1‖ ≤ (T * ‖Ms‖ + C) * ε := by
    have e : P + 1 = (P + 1 + (ε * T) • Ms) - (ε * T) • Ms := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [hMs]
    have : C * ε ^ 2 ≤ C * ε := mul_le_mul_of_nonneg_left (by nlinarith) hC
    nlinarith
  obtain ⟨-, -, X, hX, hXn⟩ := hric ε hε0 hεε₀ P Q R S hP1 hQ hR hS
  have hP' : ‖(P - Q * X) + 1 + (ε * T) • Ms‖ ≤ (C + 2 * κ * C * C) * ε ^ 2 := by
    have e : (P - Q * X) + 1 + (ε * T) • Ms = (P + 1 + (ε * T) • Ms) - Q * X := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have hQX : ‖Q * X‖ ≤ C * ε * (2 * κ * C * ε) :=
      (linfty_opNorm_mul _ _).trans (mul_le_mul hQ hXn (norm_nonneg _) (by positivity))
    nlinarith
  have h0 : ∀ {m n : Type} [Fintype m] [Fintype n] (Z : Matrix m n ℝ), Z = 0 →
      ‖Z‖ ≤ (C + 2 * κ * C * C) * ε := fun Z hZ => by rw [hZ, norm_zero]; positivity
  obtain ⟨μ, hμ, hdet0⟩ := hε (P - Q * X) 0 0 0 hP' (h0 _ rfl) (h0 _ rfl)
    (by rw [norm_zero]; positivity)
  refine ⟨μ, hμ, ?_⟩
  rw [BlockDecoupling.spectrum_decoupled P Q R S hX]
  left
  apply BlockAveraging.mem_spectrum_of_det
  have e : μ • (1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ) - fromBlocks (P - Q * X) 0 0 0 =
      fromBlocks (μ • 1 - (P - Q * X)) 0 0 (μ • 1 - 0) := by
    rw [← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp [sub_eq_add_neg]
  rw [e, det_fromBlocks_zero₂₁] at hdet0
  simpa using hdet0

end Block

/-! ## Cores and physical coordinates -/

section Core

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The `n`-state core inside the tongue: a real multiplier below `−1`.** Under the hypotheses of
`BlockAveraging.averagingN_unstable` (`(s − a)² + (d − b)² < |g/2|²`, `ρ(e^{TA_s}) < 1`, any
`O(ε²)` remainder) the monodromy has, for all small `ε > 0`, a real eigenvalue `μ < −1`. -/
@[tmio T, powerlib_foundation] theorem averagingN_real_multiplier {s d ω : ℝ} (hω : 0 < ω)
    (As : Matrix Y Y ℝ) (A : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℂ)
    (B : Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ)
    (Rm : ℝ → ℝ → Matrix (Fin 2 ⊕ Y) (Fin 2 ⊕ Y) ℝ) {ε1 CR : ℝ} (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR)
    (hg : (s - shiftRe B) ^ 2 + (d - shiftIm B) ^ 2 <
      ‖Element.pump A.toBlocks₁₁ left right / 2‖ ^ 2)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ, μ < -1 ∧ (μ : ℂ) ∈ spectrum ℂ
      ((Periodic.monodromy (fullN s d ω As A B Rm ε) (2 * Real.pi / ω) 0).map
        (algebraMap ℝ ℂ)) := by
  obtain ⟨C, hC, hblk⟩ := BlockAveraging.monodromy_blocks s d hω As A B Rm hRc hRb
  have hT : 0 < 2 * Real.pi / ω := by positivity
  have h := block_unstable_real (Y := Y) hT (Ms := slowFlowMatrix (s - shiftRe B) (d - shiftIm B)
    (Element.pump A.toBlocks₁₁ left right / 2))
    (by rw [det_slowFlowMatrix]; linarith) hρ hC
  filter_upwards [h, Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT hε1] with ε hε ⟨hε0, hεo⟩ ⟨_, hεe⟩
  obtain ⟨P, Q, R, S, heq, hP, hQ, hR, hS⟩ := hblk ε hε0 hεo.le hεe.le
  rw [heq]
  exact hε P Q R S hP hQ hR hS

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Physical coordinates inside the tongue: a real multiplier below `−1`.** Under the hypotheses
of `BlockAveraging.physical_unstable` (`|λ₁| < |g/2|`, `ρ(e^{TA_s}) < 1`), for all small `ε > 0`
the monodromy of `physJ A₀c A₀' A₁ R ω ε` has a real eigenvalue `μ < −1`. -/
@[tmio T, powerlib_foundation] theorem physical_real_multiplier {ω : ℝ} (hω : 0 < ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ} (hPQ : P * Q = 1)
    (hQP : Q * P = 1) {A0c : Matrix X X ℝ} (As : Matrix Y Y ℝ)
    (hA0 : Q * A0c * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As) (A0' : Matrix X X ℝ)
    (A1 : Matrix X X ℂ) (Rm : ℝ → ℝ → Matrix X X ℝ) {ε1 CR : ℝ} (hε1 : 0 < ε1)
    (hRc : ∀ ε, 0 < ε → ε ≤ ε1 → Continuous (Rm ε))
    (hRb : ∀ ε, 0 < ε → ε ≤ ε1 → ∀ t, ‖Rm ε t‖ ≤ CR)
    (hg : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 <
      ‖physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2‖ ^ 2)
    (hρ : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ μ : ℝ, μ < -1 ∧ (μ : ℂ) ∈ spectrum ℂ
      ((Periodic.monodromy (physJ A0c A0' A1 Rm ω ε) (2 * Real.pi / ω) 0).map
        (algebraMap ℝ ℂ)) := by
  have hn : ‖(shiftRe (Q * A0' * P) : ℂ) + (shiftIm (Q * A0' * P) : ℂ) * I‖ ^ 2 =
      shiftRe (Q * A0' * P) ^ 2 + shiftIm (Q * A0' * P) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  rw [BlockAveraging.shift_conj, hn, ← BlockAveraging.pump_conj] at hg
  have hg' : (0 - shiftRe (Q * A0' * P)) ^ 2 + (0 - shiftIm (Q * A0' * P)) ^ 2 <
      ‖Element.pump (Q.map (algebraMap ℝ ℂ) * A1 * P.map (algebraMap ℝ ℂ)).toBlocks₁₁
        left right / 2‖ ^ 2 := by
    simpa using hg
  obtain ⟨hRc', hRb'⟩ := BlockAveraging.modal_remainder (P := P) (Q := Q) hRc hRb
  have h := averagingN_real_multiplier hω As _ _ (fun ε t => Q * Rm ε t * P) hε1 hRc' hRb' hg' hρ
  filter_upwards [h, Ioo_mem_nhdsGT hε1] with ε hε ⟨hε0, hεe⟩
  rwa [BlockAveraging.spectrum_monodromy_physJ hω hPQ hQP hA0 A0' A1 Rm (hRc ε hε0 hεe.le)]

end Core

/-! ## The forced orbit -/

section Orbit

variable {X : Type*} [Fintype X] [DecidableEq X] {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The forced orbit inside the tongue: a real multiplier below `−1` with a real eigenvector
(level L1).** Under the hypotheses of `ForcedOrbit.orbit_floquet_unstable` (`|λ₁| < |g/2|`), for
all small `ε > 0` the variational matrix `t ↦ J_ε(t, y(t))` along every periodic solution with
`‖y‖ ≤ cε` is continuous and its monodromy has a real eigenvalue `μ < −1` with a real
eigenvector `w ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem orbit_real_multiplier {A : Matrix X X ℝ} {T : ℝ}
    {b : ℝ → X → ℝ} (hb : Continuous b) (hbp : ∀ t, b (t + T) = b t)
    {N : ℝ → ℝ → (X → ℝ) → X → ℝ} {K ρ ε0 : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hε0 : 0 < ε0)
    (hNc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => N ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hNp : ∀ ε t y, N ε (t + T) y = N ε t y)
    (hN0 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t, ‖N ε t 0‖ ≤ K * ε ^ 2)
    (hNL : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y1 y2, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖N ε t y1 - N ε t y2‖ ≤ K * (‖y1‖ + ‖y2‖ + ε) * ‖y1 - y2‖)
    {Jf : ℝ → ℝ → (X → ℝ) → Matrix X X ℝ} {Dx : (X → ℝ) →ₗ[ℝ] Matrix X X ℝ}
    {Du : ℝ → Matrix X X ℝ} {KJ KD : ℝ} (hKJ : 0 ≤ KJ) (hKD : 0 ≤ KD)
    (hDx : ∀ v, ‖Dx v‖ ≤ KD * ‖v‖) (hDu : Continuous Du)
    (hJc : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ContinuousOn (fun p : ℝ × (X → ℝ) => Jf ε p.1 p.2)
      (Set.univ ×ˢ Metric.closedBall 0 ρ))
    (hJ : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ t y, ‖y‖ ≤ ρ →
      ‖Jf ε t y - A - Dx y - ε • Du t‖ ≤ KJ * (‖y‖ ^ 2 + ε ^ 2))
    {yp : ℝ → X → ℝ} (hpp : ∀ t, yp (t + T) = yp t)
    (hpd : ∀ t, HasDerivAt yp (A *ᵥ yp t + b t) t)
    {ω : ℝ} (hω : 0 < ω) (hTω : T = 2 * Real.pi / ω)
    {P : Matrix X (Fin 2 ⊕ Y) ℝ} {Q : Matrix (Fin 2 ⊕ Y) X ℝ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (As : Matrix Y Y ℝ)
    (hA0 : Q * A * P = fromBlocks (complexSymm 0 (ω / 2)) 0 0 As)
    (hsr : spectralRadius ℂ ((expS As (2 * Real.pi / ω)).map (algebraMap ℝ ℂ)) < 1)
    (A0' : Matrix X X ℝ) (A1 : Matrix X X ℂ)
    (hlink : ∀ t, Dx (yp t) + Du t = A0' + modReal A1 ω t)
    (hg : ‖physLeft Q ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ physRight P)‖ ^ 2 <
      ‖physLeft Q ⬝ᵥ (A1 *ᵥ star (physRight P)) / 2‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) ∧
          (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + T) = y t) → (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (A *ᵥ y t + (ε • b t + N ε t (y t))) t) →
        Continuous (fun t => Jf ε t (y t)) ∧ ∃ μ : ℝ, μ < -1 ∧ ∃ w : X → ℝ, w ≠ 0 ∧
          Periodic.monodromy (fun t => Jf ε t (y t)) T 0 *ᵥ w = μ • w := by
  subst hTω
  obtain ⟨Minv, hL, hR⟩ := ForcedOrbit.exists_minv_of_modal hω hPQ hQP As hA0 hsr
  obtain ⟨c, ε1, CR, hc, hε1, Rm, hRc, hRb, hmain⟩ := ForcedOrbit.orbit_variational
    (by positivity) hL hR hb hbp hK hρ hε0 hNc hNp hN0 hNL hKJ hKD hDx hDu hJc hJ hpp hpd A0' A1
    hlink
  have h := physical_real_multiplier hω hPQ hQP As hA0 A0' A1 Rm hε1 hRc hRb hg hsr
  refine ⟨c, hc, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hε1] with ε ⟨h0, h1⟩
    exact (hmain ε h0 h1.le).1
  · filter_upwards [h, Ioo_mem_nhdsGT hε1] with ε hε ⟨h0, h1⟩
    intro y hy1 hy2 hy3
    rw [(hmain ε h0 h1.le).2 y hy1 hy2 hy3]
    refine ⟨?_, ?_⟩
    · have hR := hRc ε h0 h1.le
      have hM := TwoToOne.continuous_modReal A1 ω
      unfold physJ
      fun_prop
    · obtain ⟨μ, hμ, hmem⟩ := hε
      obtain ⟨w, hw, hMw⟩ := Periodic.exists_real_eigvec hmem
      exact ⟨μ, hμ, w, hw, hMw⟩

end Orbit

/-! ## The forced orbit of a smooth field -/

section Smooth

variable {X W : Type*} [Fintype X] [DecidableEq X] [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The variational matrix of a periodic drive along a periodic solution is periodic. -/
@[tmio T, powerlib_foundation] theorem smJV_periodic (F : (X → ℝ) × W → X → ℝ)
    (q0 : (X → ℝ) × W) {d : ℝ → W} {T : ℝ} (hdp : ∀ t, d (t + T) = d t) (A0' : Matrix X X ℝ)
    (ε : ℝ) {y : ℝ → X → ℝ} (hy : ∀ t, y (t + T) = y t) :
    Function.Periodic (fun t => smJV F q0 d A0' ε t (y t)) T := fun t => by
  simp only [smJV, hdp t, hy t]

/-- **The forced orbit of a `C³` field inside the tongue: a real multiplier below `−1` (level
L0).** Under the hypotheses of `ForcedOrbit.smooth_orbit_floquet_unstable_vec` (`|λ₁| < |g/2|`),
for all small `ε > 0` the variational matrix `∂ₓF(x₀ + y(t), w₀ + εd(t)) + εA₀'` along every
periodic solution with `‖y‖ ≤ cε` is continuous and `T`-periodic (`T = 2π/(2Ω)`), and its
monodromy has a real eigenvalue `μ < −1` with a real eigenvector `w ≠ 0`. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_real_multiplier_vec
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
        Continuous (fun t => smJV F q0 d A0' ε t (y t)) ∧
          Function.Periodic (fun t => smJV F q0 d A0' ε t (y t)) (2 * Real.pi / (2 * Ω)) ∧
          ∃ μ : ℝ, μ < -1 ∧ ∃ w : X → ℝ, w ≠ 0 ∧
            Periodic.monodromy (fun t => smJV F q0 d A0' ε t (y t))
              (2 * Real.pi / (2 * Ω)) 0 *ᵥ w = μ • w := by
  obtain ⟨P, Q, As, hPQ, hQP, hA0, rfl, rfl, hsr⟩ := hmod
  obtain ⟨a, ha⟩ := Periodic.exists_bound_of_periodic hd hdp (by positivity)
  obtain ⟨K, ρ, ε0, KJ, KD, hK, hρ, hε0, hKJ, hKD, hNc, hN0, hNL, hDx, hJc, hJ⟩ :=
    ForcedOrbit.smooth_estimates_vec hF hF0 hd ha A0'
  obtain ⟨hb, hbp, hNp, hDu, hpp, hpd, hlink⟩ :=
    ForcedOrbit.smooth_link_vec F q0 (by positivity) hd hdp hβ hG hz A0'
  have h := orbit_real_multiplier hb hbp hK hρ hε0 hNc hNp hN0 hNL hKJ hKD hDx hDu hJc hJ hpp
    hpd (by positivity) rfl hPQ hQP As (by rw [hA0, mul_div_cancel_left₀ _ two_ne_zero]) hsr A0' _
    hlink hg
  simp only [smNV_rhs] at h
  obtain ⟨c, hc, h1, h2⟩ := h
  refine ⟨c, hc, h1, ?_⟩
  filter_upwards [h2] with ε hε y hy1 hy2 hy3
  obtain ⟨hcont, hreal⟩ := hε y hy1 hy2 hy3
  exact ⟨hcont, smJV_periodic F q0 hdp A0' ε hy1, hreal⟩

end Smooth

section Scalar

variable {X : Type*} [Fintype X] [DecidableEq X] {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The scalar drive `V̂ cos 2Ωt` inside the tongue: a real multiplier below `−1` (level L0).**
Under the hypotheses of `ForcedOrbit.smooth_orbit_floquet_unstable` the variational matrix
`smJ` along every small periodic solution is continuous and periodic, and its monodromy has a
real eigenvalue `μ < −1` with a real eigenvector. -/
@[tmio T, powerlib_foundation] theorem smooth_orbit_real_multiplier {F : (X → ℝ) × ℝ → X → ℝ}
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
        Continuous (fun t => smJ F q0 Vh (2 * Ω) A0' ε t (y t)) ∧
          Function.Periodic (fun t => smJ F q0 Vh (2 * Ω) A0' ε t (y t))
            (2 * Real.pi / (2 * Ω)) ∧
          ∃ μ : ℝ, μ < -1 ∧ ∃ w : X → ℝ, w ≠ 0 ∧
            Periodic.monodromy (fun t => smJ F q0 Vh (2 * Ω) A0' ε t (y t))
              (2 * Real.pi / (2 * Ω)) 0 *ᵥ w = μ • w := by
  obtain ⟨hd, hdp, hβ, hG⟩ := ForcedOrbit.cos_drive F q0 Vh (by positivity : (2 * Ω) ≠ 0)
  exact smooth_orbit_real_multiplier_vec hF hF0 hΩ hd hdp hβ hG hmod hz A0' hg

end Scalar

/-! ## Grid-synchronized port models -/

section Port

open PortDisturbance
open ForcedOrbit (reparam linCV gridSrc)

variable {X : Type*} [Fintype X] [DecidableEq X] {W : Type*} [Fintype W]

/-- **Every grid-synchronized model and every chart inside the tongue: a real multiplier below
`−1`.** Under the hypotheses of `PortDisturbance.orbit_phasor_port_unstable` the variational
matrix along every small periodic solution is continuous and periodic and its monodromy has a
real eigenvalue `μ < −1` with a real eigenvector. -/
@[tmio T, powerlib_foundation] theorem orbit_phasor_port_real_multiplier {Y : Type*} [Fintype Y]
    [DecidableEq Y] {G : (X → ℝ) × ℝ → X → ℝ} {x0 : X → ℝ} {u0 : ℝ}
    (hG : ContDiffAt ℝ 3 G (x0, u0)) (hG0 : G (x0, u0) = 0) (e : X → ℝ)
    {Φ : (W → ℝ) → Fin 2 → ℝ} (hΦ : ContDiffAt ℝ 3 Φ 0) (hΦ0 : Φ 0 = ![u0, 0])
    {w : W → ℂ} {v θ : ℂ} (hvθ : linCV (fderiv ℝ Φ 0) w = gridSrc v θ) {Ω : ℝ} (hΩ : 0 < Ω)
    {r u : X → ℂ}
    (hmod : ∃ (P : Matrix X (Fin 2 ⊕ Y) ℝ) (Q : Matrix (Fin 2 ⊕ Y) X ℝ) (As : Matrix Y Y ℝ),
      P * Q = 1 ∧ Q * P = 1 ∧ Q * matX G (x0, u0) * P = fromBlocks (complexSymm 0 Ω) 0 0 As ∧
      physLeft Q = u ∧ physRight P = r ∧
      spectralRadius ℂ ((expS As (2 * Real.pi / (2 * Ω))).map (algebraMap ℝ ℂ)) < 1)
    {z : X → ℂ}
    (hz : (((2 * Ω : ℝ) : ℂ) * I) • z - (matX G (x0, u0)).map (algebraMap ℝ ℂ) *ᵥ z =
      v • ofv (fderiv ℝ G (x0, u0) (0, 1)) - ((((2 * Ω : ℝ) : ℂ) * I) * θ) • ofv e)
    (A0' : Matrix X X ℝ)
    (hg : ‖u ⬝ᵥ (A0'.map (algebraMap ℝ ℂ) *ᵥ r)‖ ^ 2 <
      ‖u ⬝ᵥ ((DxC (smDx G (x0, u0)) z + v • (ForcedOrbit.smM1 G (x0, u0)).map
        (algebraMap ℝ ℂ)) *ᵥ star r) / 2‖ ^ 2) :
    ∃ c, 0 ≤ c ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ y : ℝ → X → ℝ,
        (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) ∧ (∀ t, ‖y t‖ ≤ c * ε) ∧
          ∀ t, HasDerivAt y (reparam (phasor G e) Φ ((x0, (0 : W → ℝ)).1 + y t,
            (x0, (0 : W → ℝ)).2 + ε • harm w (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y : ℝ → X → ℝ, (∀ t, y (t + 2 * Real.pi / (2 * Ω)) = y t) →
        (∀ t, ‖y t‖ ≤ c * ε) →
          (∀ t, HasDerivAt y (reparam (phasor G e) Φ ((x0, (0 : W → ℝ)).1 + y t,
            (x0, (0 : W → ℝ)).2 + ε • harm w (2 * Ω) t) + ε • (A0' *ᵥ y t)) t) →
        Continuous (fun t => smJV (reparam (phasor G e) Φ) (x0, 0) (harm w (2 * Ω)) A0' ε t
          (y t)) ∧
          Function.Periodic (fun t => smJV (reparam (phasor G e) Φ) (x0, 0) (harm w (2 * Ω))
            A0' ε t (y t)) (2 * Real.pi / (2 * Ω)) ∧
          ∃ μ : ℝ, μ < -1 ∧ ∃ w' : X → ℝ, w' ≠ 0 ∧
            Periodic.monodromy (fun t => smJV (reparam (phasor G e) Φ) (x0, 0)
              (harm w (2 * Ω)) A0' ε t (y t)) (2 * Real.pi / (2 * Ω)) 0 *ᵥ w' = μ • w' := by
  obtain ⟨hF, hF0, hm, hzF, hA1⟩ := phasor_port_data hG hG0 e hΦ hΦ0 hvθ hz
  rw [← hm] at hmod
  obtain ⟨hd, hdp, hβ, hGw⟩ :=
    ForcedOrbit.harm_drive (reparam (phasor G e) Φ) (x0, 0) w (by positivity : (2 * Ω) ≠ 0)
  exact smooth_orbit_real_multiplier_vec hF hF0 hΩ hd hdp hβ hGw hmod hzF A0'
    (by rw [← hA1] at hg; exact hg)

end Port

end powerlib.ParametricResonance.TongueRealMultiplier
