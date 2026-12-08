import theorem.Periodic.HarmonicTransfer
import theorem.Periodic.Persistence

/-! # Frequency conversion by a periodic pump

A linear time-periodic system `ẋ = (A₀ + A₁(t)) x + B u(t)` converts frequencies: the EMP steady
state `x = e^{iωt} p` of `theorem/Periodic/HarmonicTransfer.lean` driven at `ω` has harmonics
`c_k(p)` at `ω + kΩ`, `Ω = 2π/T`, and these satisfy the exact harmonic-balance equations
`(i(ω + kΩ) I − A₀) c_k(p) = c_k(b) + c_k(A₁ p)`. For a weak pump `A₁ = ε A₁'` the converted
harmonics are first order in `ε`: `c_k(p) = ε (i(ω + kΩ) I − A₀)⁻¹ c_k(A₁') (iωI − A₀)⁻¹ v + O(ε²)`
(`k ≠ 0`), with an explicit `ε²` constant built from a transition bound, the resolvent of the
pumped monodromy matrix at `e^{iωT}` and `‖A₁'‖`. In particular `H_{±1}(ω)` is
`ε (i(ω ± Ω) I − A₀)⁻¹ Â₁,±₁ (iωI − A₀)⁻¹ B + O(ε²)`, `Â₁,ₖ` the `k`-th Fourier coefficient of
the pump: the input at `ω` appears at `ω ± Ω` with the pump harmonic as conversion gain.

Scope.
* `A₀` constant real, `A₁` continuous real `T`-periodic, finite state space, sup norm, operator
  `L∞` norm; complex inputs `e^{iωt} b(t)` (`b` continuous; constant `v = B u` for the
  conversion theorem); EMP responses are global solutions with `T`-periodic profile.
* The remainder bound is explicit for one `ε`: it assumes `‖Φ_ε(t, s)‖ ≤ K` on
  `0 ≤ s ≤ t ≤ T` (available from `Periodic.norm_transition_le` with `‖A₀‖ + |ε| ‖A₁'‖`) and
  `‖(e^{iωT} I − M_ε)⁻¹‖ ≤ K_R`; the uniform `O(ε²)` over an `ε`-interval (under
  `det(e^{iωT} I − e^{TA₀}) ≠ 0`) is `FrequencyConversionUniform.conversion_first_order_uniform`.
* Generic linear-systems mathematics; no model family.

Source: N. M. Wereley, *Analysis and control of linear periodically time varying systems*, PhD
thesis, MIT (1991) (harmonic balance of EMP signals, the harmonic transfer function as a Toeplitz
operator); E. Möllerstedt, *Dynamic analysis of harmonics in electrical systems*, PhD thesis,
Lund (2000); IEEE PES TR-110 "Forced Oscillations in Power Systems" (2023) §3.5 (harmonic-by-
harmonic forced response); ENTSO-E/WindEurope Technical Group on Forced Oscillations Report
(2026) (frequency coupling of converter-dominated systems: a perturbation at `f` appears at
`f ± f_pump`).

Results.
* `fourierCoeffOn_add`, `fourierCoeffOn_mulVec` — additivity and matrix linearity of the
  Fourier coefficients of continuous vector signals.
* `harmonic_balance` — `(i(ω + kΩ) I − A₀) c_k(p) = c_k(b) + c_k(A₁ p)` for every EMP response
  and every `k` (exact, any pump amplitude).
* `norm_emp_le` — `‖x(t)‖ ≤ K K_R K C T + K C T` on `[0, T]` for every EMP response to
  `e^{iωt} c(t)`, `‖c‖ ≤ C`.
* `conversion_first_order` — for `A = A₀ + ε A₁`, `k ≠ 0`: `‖c_k(p) − ε (i(ω + kΩ) I −
  A₀)⁻¹ c_k(A₁) p₀‖ ≤ ε² ‖(i(ω + kΩ) I − A₀)⁻¹‖ L₁² ‖p₀‖ K T (K K_R + 1)`, `p₀ = (iωI − A₀)⁻¹ v`.

Corrections.
None: the first-order term is the one obtained from the first Picard/monodromy term; here it is
derived from the exact harmonic balance, which also gives its explicit `ε²` remainder.
-/

noncomputable section
namespace powerlib.Periodic.FrequencyConversion

open Set Matrix Function Complex Filter Topology
open scoped Matrix.Norms.Operator
open powerlib.Periodic.HarmonicTransfer

variable {X : Type*} [Fintype X] [DecidableEq X] {T : ℝ}

/-! ## Linearity of the Fourier coefficients of continuous vector signals -/

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem fourierCoeffOn_add (hT : 0 < T) {p q : ℝ → X → ℂ}
    (hp : Continuous p) (hq : Continuous q) (k : ℤ) :
    fourierCoeffOn hT (fun t => p t + q t) k = fourierCoeffOn hT p k + fourierCoeffOn hT q k := by
  have hf : Continuous fun x : ℝ => (fourier (-k) (x : AddCircle (T - 0)) : ℂ) :=
    (fourier (-k)).continuous.comp (AddCircle.continuous_mk' _)
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral,
    ← smul_add]
  congr 1
  simp only [smul_add]
  exact intervalIntegral.integral_add ((hf.smul hp).intervalIntegrable 0 T)
    ((hf.smul hq).intervalIntegrable 0 T)

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] theorem fourierCoeffOn_mulVec (hT : 0 < T) {Y : Type*}
    [Fintype Y] (N : Matrix Y X ℂ) {p : ℝ → X → ℂ} (hp : Continuous p) (k : ℤ) :
    fourierCoeffOn hT (fun t => N *ᵥ p t) k = N *ᵥ fourierCoeffOn hT p k := by
  have hf : Continuous fun x : ℝ => (fourier (-k) (x : AddCircle (T - 0)) : ℂ) :=
    (fourier (-k)).continuous.comp (AddCircle.continuous_mk' _)
  set L : (X → ℂ) →L[ℂ] (Y → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin N) with hL
  have hLv : ∀ v, L v = N *ᵥ v := fun v => rfl
  have hc := L.intervalIntegral_comp_comm (μ := MeasureTheory.volume) (a := 0) (b := T)
    (f := fun x => (fourier (-k) (x : AddCircle (T - 0)) : ℂ) • p x)
    ((hf.smul hp).intervalIntegrable 0 T)
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, ← hLv, L.map_smul_of_tower, ← hc]
  congr 2
  funext x
  rw [L.map_smul, hLv]

/-! ## Harmonic balance -/

omit [DecidableEq X] in
@[tmio T, powerlib_foundation] private theorem hasDerivAt_cexp_neg (ω t : ℝ) :
    HasDerivAt (fun t : ℝ => cexp (-(↑(ω * t) * I))) (cexp (-(↑(ω * t) * I)) * -(↑ω * I)) t := by
  have h0 : HasDerivAt (fun t : ℝ => (↑(ω * t) : ℂ) * I) (↑ω * I) t := by
    have := ((hasDerivAt_id t).const_mul ω).ofReal_comp.mul_const I
    simpa using this
  exact h0.neg.cexp

/-- **Harmonic balance of an EMP response.** Split the state matrix as `A(t) = A₀ + A₁(t)` with
`A₀` constant and `A₁` continuous. Every global solution `x = e^{iωt} p` of
`ẋ = A(t) x + e^{iωt} b(t)` with `p` `T`-periodic (`b` continuous) has, for every `k ∈ ℤ`,
`(i(ω + kΩ) I − A₀) c_k(p) = c_k(b) + c_k(A₁ p)`, `Ω = 2π/T`: the harmonic `k` of the
response is driven by the harmonic `k` of the input and by the pump `A₁` acting on the other
harmonics. -/
@[tmio T, powerlib_foundation] theorem harmonic_balance (hT : 0 < T) (A₀ : Matrix X X ℝ)
    {A₁ : ℝ → Matrix X X ℝ} (hA₁ : Continuous A₁) {b : ℝ → X → ℂ} (hb : Continuous b) {ω : ℝ}
    {x : ℝ → X → ℂ}
    (hx : ∀ t, HasDerivAt x
      (Linear.complexify (A₀ + A₁ t) *ᵥ x t + cexp (↑(ω * t) * I) • b t) t)
    (hper : Periodic (fun t => cexp (-(↑(ω * t) * I)) • x t) T) (k : ℤ) :
    Linear.characteristicMatrix A₀ (↑(ω + 2 * Real.pi * k / T) * I) *ᵥ
        fourierCoeffOn hT (fun t => cexp (-(↑(ω * t) * I)) • x t) k =
      fourierCoeffOn hT b k +
        fourierCoeffOn hT (fun t => Linear.complexify (A₁ t) *ᵥ
          (cexp (-(↑(ω * t) * I)) • x t)) k := by
  set p : ℝ → X → ℂ := fun t => cexp (-(↑(ω * t) * I)) • x t with hpdef
  have hxc : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have hec : Continuous fun t : ℝ => cexp (-(↑(ω * t) * I)) := by fun_prop
  have hpc : Continuous p := hec.smul hxc
  have hA₁c : Continuous fun t => Linear.complexify (A₁ t) :=
    hA₁.matrix_map (continuous_algebraMap ℝ ℂ)
  have hA₁p : Continuous fun t => Linear.complexify (A₁ t) *ᵥ p t := hA₁c.matrix_mulVec hpc
  set p' : ℝ → X → ℂ := fun t => (Linear.complexify A₀ *ᵥ p t - (↑ω * I) • p t) +
    (Linear.complexify (A₁ t) *ᵥ p t + b t) with hp'def
  have hp : ∀ t, HasDerivAt p (p' t) t := by
    intro t
    refine ((hasDerivAt_cexp_neg ω t).smul (hx t)).congr_deriv ?_
    have hsplit : Linear.complexify (A₀ + A₁ t) =
        Linear.complexify A₀ + Linear.complexify (A₁ t) := by
      ext i j; simp
    have hee : cexp (-(↑(ω * t) * I)) * cexp (↑(ω * t) * I) = 1 := by
      rw [← Complex.exp_add]; simp
    simp only [hp'def, hpdef, Matrix.mulVec_smul]
    rw [hsplit, Matrix.add_mulVec, smul_add, smul_add, smul_smul, hee, one_smul, smul_smul]
    module
  have hc1 : Continuous fun t => Linear.complexify A₀ *ᵥ p t := continuous_const.matrix_mulVec hpc
  have hc2 : Continuous fun t => (↑ω * I : ℂ) • p t := hpc.const_smul (↑ω * I : ℂ)
  have hc2' : Continuous fun t => (-(↑ω * I) : ℂ) • p t := hpc.const_smul (-(↑ω * I) : ℂ)
  have hc12 : Continuous fun t => Linear.complexify A₀ *ᵥ p t - (↑ω * I : ℂ) • p t := hc1.sub hc2
  have hc3 : Continuous fun t => Linear.complexify (A₁ t) *ᵥ p t + b t := hA₁p.add hb
  have hp'c : Continuous p' := hc12.add hc3
  have hperT : p T = p 0 := by simpa using hper 0
  have hd := fourierCoeffOn_deriv hT hp hp'c hperT k
  have e1 := fourierCoeffOn_add hT hc12 hc3 k
  have e2 := fourierCoeffOn_add hT hA₁p hb k
  have e3 := fourierCoeffOn_add hT hc1 hc2' k
  have e4 : fourierCoeffOn hT (fun t => (-(↑ω * I) : ℂ) • p t) k =
      (-(↑ω * I)) • fourierCoeffOn hT p k := fourierCoeffOn.const_smul _ _ _ _
  simp only [neg_smul, ← sub_eq_add_neg] at e3 e4
  rw [hp'def] at hd
  rw [e1, e2, e3, e4, fourierCoeffOn_mulVec hT _ hpc] at hd
  rw [Linear.characteristicMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hs : (↑(ω + 2 * Real.pi * k / T) * I : ℂ) = ↑ω * I + 2 * Real.pi * k / T * I := by
    push_cast; ring
  rw [hs, add_smul, ← hd]
  abel

/-! ## A sup bound for EMP responses -/

section Bound

variable {A : ℝ → Matrix X X ℝ}

/-- **Sup bound for an EMP response.** Let `‖Φ(t, s)‖ ≤ K` for `0 ≤ s ≤ t ≤ T`, `‖c(t)‖ ≤ C`
for all `t`, `det(e^{iωT} I − M) ≠ 0` and `‖(e^{iωT} I − M)⁻¹‖ ≤ K_R`. Every EMP response
`x = e^{iωt} p` to `e^{iωt} c(t)` (`c` continuous, `T`-periodic) satisfies
`‖x(t)‖ = ‖p(t)‖ ≤ K K_R K C T + K C T` on `[0, T]`. -/
@[tmio T, powerlib_foundation] theorem norm_emp_le (hA : Continuous A) (hP : Periodic A T)
    (hT : 0 ≤ T) {c : ℝ → X → ℂ} (hc : Continuous c) (hcP : Periodic c T) {ω C K KR : ℝ}
    (hC : ∀ t, ‖c t‖ ≤ C) (hK : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ‖transition A t s‖ ≤ K)
    (hdet : (Linear.characteristicMatrix (monodromy A T 0) (cexp (↑(ω * T) * I))).det ≠ 0)
    (hKR : ‖(Linear.characteristicMatrix (monodromy A T 0) (cexp (↑(ω * T) * I)))⁻¹‖ ≤ KR)
    {x : ℝ → X → ℂ}
    (hx : ∀ t, HasDerivAt x (Linear.complexify (A t) *ᵥ x t + cexp (↑(ω * t) * I) • c t) t)
    (hper : Periodic (fun t => cexp (-(↑(ω * t) * I)) • x t) T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖x t‖ ≤ K * (KR * (K * C * T)) + K * C * T := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 0 le_rfl le_rfl hT)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hKR0 : 0 ≤ KR := (norm_nonneg _).trans hKR
  have hf := continuous_empInput hc ω
  have hint : ∀ τ, 0 ≤ τ → τ ≤ T → ‖∫ s in (0 : ℝ)..τ,
      Linear.complexify (transition A τ s) *ᵥ empInput ω c s‖ ≤ K * C * τ := by
    intro τ hτ0 hτT
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := τ) (C := K * C)
      (f := fun s => Linear.complexify (transition A τ s) *ᵥ empInput ω c s) (fun s hs => by
        rw [uIoc_of_le hτ0] at hs
        calc ‖Linear.complexify (transition A τ s) *ᵥ empInput ω c s‖ ≤
              ‖Linear.complexify (transition A τ s)‖ * ‖empInput ω c s‖ :=
              Matrix.linfty_opNorm_mulVec _ _
          _ ≤ K * C := by
            rw [LTI.norm_map_algebraMap, empInput, norm_smul, Complex.norm_exp_ofReal_mul_I,
              one_mul]
            exact mul_le_mul (hK s τ hs.1.le hs.2 hτT) (hC s) (norm_nonneg _) hK0)
    rwa [sub_zero, abs_of_nonneg hτ0] at h
  have htw := (twisted_iff hA hP hf (empInput_add_period hcP ω) (x := x) hx).mp
    ((twisted_iff_periodic ω x).mpr hper)
  have hx0 : x 0 = (Linear.characteristicMatrix (monodromy A T 0) (cexp (↑(ω * T) * I)))⁻¹ *ᵥ
      cperiodForcing A (empInput ω c) T := by
    rw [← htw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have hx0n : ‖x 0‖ ≤ KR * (K * C * T) := by
    rw [hx0]
    exact (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul hKR (hint T hT le_rfl) (norm_nonneg _) hKR0)
  have hrep := cforced_eq_cresponse hA hf hx 0
  conv_lhs => rw [hrep]
  unfold cresponse
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
    rw [LTI.norm_map_algebraMap]
    exact mul_le_mul (hK 0 t le_rfl ht.1 ht.2) hx0n (norm_nonneg _) hK0
  · exact (hint t ht.1 ht.2).trans (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hK0 hC0))

end Bound

/-! ## Frequency conversion by a weak pump -/

section Pump

variable {A₀ : Matrix X X ℝ} {A₁ : ℝ → Matrix X X ℝ}

/-- **Frequency conversion to first order, with an explicit remainder.** Let
`A(t) = A₀ + ε A₁(t)` with `A₁` continuous, `T`-periodic, `‖A₁(t)‖ ≤ L₁`, let `iω` and
`i(ω + kΩ)` (`k ≠ 0`, `Ω = 2π/T`) not be eigenvalues of `A₀`, `p₀ = (iωI − A₀)⁻¹ v` the unpumped
response, and let the pumped system have `‖Φ(t, s)‖ ≤ K` (`0 ≤ s ≤ t ≤ T`) and
`‖(e^{iωT} I − M)⁻¹‖ ≤ K_R`. Then every EMP response `x = e^{iωt} p` to `e^{iωt} v` satisfies
`‖c_k(p) − ε (i(ω + kΩ) I − A₀)⁻¹ c_k(A₁) p₀‖ ≤ ε² ‖(i(ω + kΩ) I − A₀)⁻¹‖ L₁² ‖p₀‖ K T (K K_R + 1)`
(`c_k(A₁) p₀ = c_k(t ↦ A₁(t) p₀)`): the input at `ω` appears at `ω + kΩ` with the gain
`ε (i(ω + kΩ) I − A₀)⁻¹ Â₁,ₖ (iωI − A₀)⁻¹`, up to `O(ε²)`. -/
@[tmio T, powerlib_foundation] theorem conversion_first_order (hT : 0 < T)
    (hA₁ : Continuous A₁) (hA₁P : Periodic A₁ T) {L₁ : ℝ} (hL₁ : ∀ t, ‖A₁ t‖ ≤ L₁) (ε : ℝ)
    (v : X → ℂ) {ω : ℝ} {k : ℤ} (hk : k ≠ 0)
    (h0 : (Linear.characteristicMatrix A₀ (↑ω * I)).det ≠ 0)
    {K KR : ℝ}
    (hK : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ‖transition (fun t => A₀ + ε • A₁ t) t s‖ ≤ K)
    (hdet : (Linear.characteristicMatrix (monodromy (fun t => A₀ + ε • A₁ t) T 0)
      (cexp (↑(ω * T) * I))).det ≠ 0)
    (hKR : ‖(Linear.characteristicMatrix (monodromy (fun t => A₀ + ε • A₁ t) T 0)
      (cexp (↑(ω * T) * I)))⁻¹‖ ≤ KR)
    (hkdet : (Linear.characteristicMatrix A₀ (↑(ω + 2 * Real.pi * k / T) * I)).det ≠ 0)
    {x : ℝ → X → ℂ}
    (hx : ∀ t, HasDerivAt x
      (Linear.complexify (A₀ + ε • A₁ t) *ᵥ x t + cexp (↑(ω * t) * I) • v) t)
    (hper : Periodic (fun t => cexp (-(↑(ω * t) * I)) • x t) T) :
    ‖fourierCoeffOn hT (fun t => cexp (-(↑(ω * t) * I)) • x t) k -
        ε • ((Linear.characteristicMatrix A₀ (↑(ω + 2 * Real.pi * k / T) * I))⁻¹ *ᵥ
          fourierCoeffOn hT (fun t => Linear.complexify (A₁ t) *ᵥ
            ((Linear.characteristicMatrix A₀ (↑ω * I))⁻¹ *ᵥ v)) k)‖ ≤
      ε ^ 2 * ‖(Linear.characteristicMatrix A₀ (↑(ω + 2 * Real.pi * k / T) * I))⁻¹‖ *
        (L₁ ^ 2 * ‖(Linear.characteristicMatrix A₀ (↑ω * I))⁻¹ *ᵥ v‖ * (K * T * (K * KR + 1))) := by
  set Nk := Linear.characteristicMatrix A₀ (↑(ω + 2 * Real.pi * k / T) * I) with hNk
  set p₀ := (Linear.characteristicMatrix A₀ (↑ω * I))⁻¹ *ᵥ v with hp₀
  set p : ℝ → X → ℂ := fun t => cexp (-(↑(ω * t) * I)) • x t with hpdef
  have hxc : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have hpc : Continuous p := by rw [hpdef]; fun_prop
  have hA₁c : Continuous fun t => Linear.complexify (A₁ t) :=
    hA₁.matrix_map (continuous_algebraMap ℝ ℂ)
  have hAε : Continuous fun t => A₀ + ε • A₁ t := continuous_const.add (hA₁.const_smul ε)
  have hAεP : Periodic (fun t => A₀ + ε • A₁ t) T := fun t => by simp only [hA₁P t]
  -- harmonic balance for the pumped system
  have hb := harmonic_balance hT A₀ (A₁ := fun t => ε • A₁ t) (hA₁.const_smul ε)
    (b := fun _ => v) continuous_const hx hper k
  rw [fourierCoeffOn_const] at hb
  simp only [hk, ↓reduceIte, zero_add] at hb
  have hcp : fourierCoeffOn hT p k = Nk⁻¹ *ᵥ
      fourierCoeffOn hT (fun t => Linear.complexify (ε • A₁ t) *ᵥ p t) k := by
    rw [← hb, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hkdet),
      Matrix.one_mulVec]
  -- split `p = p₀ + (p − p₀)`
  have hsm : ∀ t (w : X → ℂ), Linear.complexify (ε • A₁ t) *ᵥ w =
      (ε : ℂ) • (Linear.complexify (A₁ t) *ᵥ w) := by
    intro t w
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hsplit : (fun t => Linear.complexify (ε • A₁ t) *ᵥ p t) = fun t =>
      (ε : ℂ) • (Linear.complexify (A₁ t) *ᵥ p₀) +
        (ε : ℂ) • (Linear.complexify (A₁ t) *ᵥ (p t - p₀)) := by
    funext t
    rw [hsm, ← smul_add, ← Matrix.mulVec_add, add_sub_cancel]
  have hc1 : Continuous fun t => Linear.complexify (A₁ t) *ᵥ p₀ :=
    hA₁c.matrix_mulVec continuous_const
  have hc2 : Continuous fun t => Linear.complexify (A₁ t) *ᵥ (p t - p₀) :=
    hA₁c.matrix_mulVec (hpc.sub continuous_const)
  have hc1' : Continuous fun t => (ε : ℂ) • (Linear.complexify (A₁ t) *ᵥ p₀) :=
    hc1.const_smul (ε : ℂ)
  have hc2' : Continuous fun t => (ε : ℂ) • (Linear.complexify (A₁ t) *ᵥ (p t - p₀)) :=
    hc2.const_smul (ε : ℂ)
  have hlin : fourierCoeffOn hT (fun t => Linear.complexify (ε • A₁ t) *ᵥ p t) k =
      (ε : ℂ) • fourierCoeffOn hT (fun t => Linear.complexify (A₁ t) *ᵥ p₀) k +
        (ε : ℂ) • fourierCoeffOn hT (fun t => Linear.complexify (A₁ t) *ᵥ (p t - p₀)) k := by
    have e1 := fourierCoeffOn_add hT hc1' hc2' k
    have e2 : fourierCoeffOn hT (fun t => (ε : ℂ) • (Linear.complexify (A₁ t) *ᵥ p₀)) k =
        (ε : ℂ) • fourierCoeffOn hT (fun t => Linear.complexify (A₁ t) *ᵥ p₀) k :=
      fourierCoeffOn.const_smul _ _ _ _
    have e3 : fourierCoeffOn hT
        (fun t => (ε : ℂ) • (Linear.complexify (A₁ t) *ᵥ (p t - p₀))) k =
        (ε : ℂ) • fourierCoeffOn hT (fun t => Linear.complexify (A₁ t) *ᵥ (p t - p₀)) k :=
      fourierCoeffOn.const_smul _ _ _ _
    rw [hsplit, e1, e2, e3]
  have hrem : fourierCoeffOn hT p k -
      ε • (Nk⁻¹ *ᵥ fourierCoeffOn hT (fun t => Linear.complexify (A₁ t) *ᵥ p₀) k) =
      (ε : ℂ) • (Nk⁻¹ *ᵥ
        fourierCoeffOn hT (fun t => Linear.complexify (A₁ t) *ᵥ (p t - p₀)) k) := by
    rw [hcp, hlin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      ← Complex.coe_smul]
    abel
  -- the deviation `p − p₀` is the EMP response to `e^{iωt} ε A₁(t) p₀`
  have hcharv : Linear.characteristicMatrix A₀ (↑ω * I) *ᵥ p₀ = v := by
    rw [hp₀, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h0),
      Matrix.one_mulVec]
  set y : ℝ → X → ℂ := fun t => x t - cexp (↑(ω * t) * I) • p₀ with hy
  have he : ∀ t, HasDerivAt (fun t : ℝ => cexp (↑(ω * t) * I))
      (cexp (↑(ω * t) * I) * (↑ω * I)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (↑(ω * t) : ℂ) * I) (↑ω * I) t := by
      have := ((hasDerivAt_id t).const_mul ω).ofReal_comp.mul_const I
      simpa using this
    exact h1.cexp
  have hyd : ∀ t, HasDerivAt y (Linear.complexify (A₀ + ε • A₁ t) *ᵥ y t +
      cexp (↑(ω * t) * I) • ((ε : ℂ) • (Linear.complexify (A₁ t) *ᵥ p₀))) t := by
    intro t
    refine ((hx t).sub ((he t).smul_const p₀)).congr_deriv ?_
    have hA : Linear.complexify (A₀ + ε • A₁ t) =
        Linear.complexify A₀ + (ε : ℂ) • Linear.complexify (A₁ t) := by
      ext i j; simp
    have hA0 : Linear.complexify A₀ *ᵥ p₀ = (↑ω * I) • p₀ - v := by
      rw [← hcharv, Linear.characteristicMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      abel
    simp only [hy, Matrix.mulVec_sub, Matrix.mulVec_smul, hA, Matrix.add_mulVec,
      Matrix.smul_mulVec, hA0, smul_sub, smul_add, smul_smul]
    module
  have hyper : Periodic (fun t => cexp (-(↑(ω * t) * I)) • y t) T := by
    have hq : (fun t => cexp (-(↑(ω * t) * I)) • y t) = fun t => p t - p₀ := by
      funext t
      simp only [hy, hpdef, smul_sub, smul_smul, ← Complex.exp_add,
        show -(↑(ω * t) * I) + ↑(ω * t) * I = (0 : ℂ) by ring, Complex.exp_zero, one_smul]
    rw [hq]
    intro t
    simp only [hper t]
  have hcc : Continuous fun t => (ε : ℂ) • (Linear.complexify (A₁ t) *ᵥ p₀) := hc1'
  have hccP : Periodic (fun t => (ε : ℂ) • (Linear.complexify (A₁ t) *ᵥ p₀)) T :=
    fun t => by simp only [hA₁P t]
  have hCb : ∀ t, ‖(ε : ℂ) • (Linear.complexify (A₁ t) *ᵥ p₀)‖ ≤ |ε| * (L₁ * ‖p₀‖) := by
    intro t
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((Matrix.linfty_opNorm_mulVec _ _).trans ?_) (abs_nonneg _)
    rw [LTI.norm_map_algebraMap]
    exact mul_le_mul_of_nonneg_right (hL₁ t) (norm_nonneg _)
  have hdev : ∀ t ∈ Icc 0 T, ‖Linear.complexify (A₁ t) *ᵥ (p t - p₀)‖ ≤
      L₁ * (|ε| * (L₁ * ‖p₀‖) * (K * T * (K * KR + 1))) := by
    intro t ht
    have hyb := norm_emp_le hAε hAεP hT.le hcc hccP hCb hK hdet hKR hyd hyper ht
    have hpy : p t - p₀ = cexp (-(↑(ω * t) * I)) • y t := by
      simp only [hy, hpdef, smul_sub, smul_smul, ← Complex.exp_add,
        show -(↑(ω * t) * I) + ↑(ω * t) * I = (0 : ℂ) by ring, Complex.exp_zero, one_smul]
    have hL0 : 0 ≤ L₁ := (norm_nonneg _).trans (hL₁ 0)
    refine (Matrix.linfty_opNorm_mulVec _ _).trans ?_
    have hn1 : ‖cexp (-(↑(ω * t) * I))‖ = 1 := by
      rw [show -(↑(ω * t) * I) = ↑(-(ω * t)) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [LTI.norm_map_algebraMap, hpy, norm_smul, hn1, one_mul]
    refine mul_le_mul (hL₁ t) (hyb.trans (le_of_eq (by ring))) (norm_nonneg _) hL0
  rw [hrem, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hcoef := norm_fourierCoeffOn_le hT hdev k
  calc |ε| * ‖Nk⁻¹ *ᵥ fourierCoeffOn hT (fun t => Linear.complexify (A₁ t) *ᵥ (p t - p₀)) k‖
      ≤ |ε| * (‖Nk⁻¹‖ * (L₁ * (|ε| * (L₁ * ‖p₀‖) * (K * T * (K * KR + 1))))) :=
        mul_le_mul_of_nonneg_left ((Matrix.linfty_opNorm_mulVec _ _).trans
          (mul_le_mul_of_nonneg_left hcoef (norm_nonneg _))) (abs_nonneg _)
    _ = ε ^ 2 * ‖Nk⁻¹‖ * (L₁ ^ 2 * ‖p₀‖ * (K * T * (K * KR + 1))) := by
        rw [show ε ^ 2 = |ε| * |ε| by rw [abs_mul_abs_self, sq]]
        ring

end Pump

end powerlib.Periodic.FrequencyConversion
