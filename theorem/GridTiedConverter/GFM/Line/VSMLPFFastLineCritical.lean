import theorem.GridTiedConverter.GFM.Line.VSMLPFFastLineBoundary

/-! # The VSM with a power filter on a dynamic line, part `FastLineCritical`

Part `FastLineCritical` of the proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`.

Source: proof split of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary, the
literature and the complete results are stated in the header of
`theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.

Results
* `Model.exists_routh_sandwich` — **Routh boundary at `D_line(1 + O(ε²))`, static form.** For
  `E ≠ 0`, `R, X, M > 0` and `K > 0` there are `C > 0` and `ε₀ > 0` such that on every line of time
  scale `ε ∈ (0, ε₀)` a positive damping `D ≥ D_line(ε)(1 + C ε²)` meets the quartic Routh
  conditions and a positive damping `D ≤ D_line(ε)(1 − C ε²)` strictly violates them (the
  first-order form of `VSM.Model.exists_routh_sandwich_two`).
* `Model.Dcrit` — The critical damping at scale `ε`: the infimum of the positive dampings whose
  model meets the quartic Routh conditions (by `VSM.mem_den_locallyExponentiallyStable_iff` the
  boundary of local exponential stability of a balanced physical model).
* `Model.isBigO_Dcrit_sub` — **`D_crit = D_line (1 + c₂ ε² + O(ε⁴))` as `ε = 1/ω₀ → 0⁺`** (`R, X`
  fixed, `L = ε X`): for `E ≠ 0`, `R, X, M > 0` and `K > 0`,
  `D_crit(ε)/D_line(ε) − 1 − c₂ ε² = O(ε⁴)` with the second-order coefficient
  `c₂ = 2 (K/M)(1 − r²)/(1 + r²)²`, `r = R/X` (`VSM.Model.DcritCoeff`;
  `VSM.Model.exists_routh_sandwich_two`).
* `Model.isBigO_Dcrit` — **`D_crit = D_line (1 + O(ε²))` as `ε = 1/ω₀ → 0⁺`** (`R, X` fixed,
  `L = ε X`): for `E ≠ 0`, `R, X, M > 0` and `K > 0`, `D_crit(ε)/D_line(ε) − 1 = O(ε²)` (the
  first-order form of `VSM.Model.isBigO_Dcrit_sub`).
* `Model.atScale_mem_den_sandwich` — **The full model's boundary is `D_line (1 + O(ε²))`.** For a
  balanced physical model with `R > 0` and `K > 0` there are `C > 0` and `ε₀ > 0` such that on every
  line of time scale `ε ∈ (0, ε₀)` (same reactance, power curve and set-point) the model with
  damping `D ≥ D_line(ε)(1 + C ε²)` is locally exponentially stable and the model with positive
  damping `D ≤ D_line(ε)(1 − C ε²)` is unstable.

Scope.
* One proof step of `theorem.GridTiedConverter.GFM.Line.VSMLPF`; the model boundary is stated in
  `theorem.GridTiedConverter.GFM.Line.VSMLPFPolynomial`.
-/

noncomputable section
namespace powerlib.GFM.Line
open powerlib.Dynamics (State)
open Set

namespace VSM
open Filter Topology Asymptotics

/-- **Routh boundary at `D_line(1 + O(ε²))`, static form.** For `E ≠ 0`, `R, X, M > 0` and
`K > 0` there are `C > 0` and `ε₀ > 0` such that on every line of time scale `ε ∈ (0, ε₀)` a
positive damping `D ≥ D_line(ε)(1 + C ε²)` meets the quartic Routh conditions and a positive
damping `D ≤ D_line(ε)(1 − C ε²)` strictly violates them (the first-order form of
`VSM.Model.exists_routh_sandwich_two`). -/
@[tmio M, powerlib_domain] theorem Model.exists_routh_sandwich (m : Model) (hE : m.g.E ≠ 0)
    (hR : 0 < m.g.R) (hX : 0 < m.g.X) (hM : 0 < m.g.M) (hK : 0 < m.K) :
    ∃ C : ℝ, 0 < C ∧ ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → ∀ D : ℝ, 0 < D →
      (m.DlineAt ε * (1 + C * ε ^ 2) ≤ D → (m.atScale ε D).Routh) ∧
      (D ≤ m.DlineAt ε * (1 - C * ε ^ 2) → (m.atScale ε D).RouthViolation) := by
  obtain ⟨C, hC, ε0, hε0, H⟩ := m.exists_routh_sandwich_two hE hR hX hM hK
  refine ⟨|m.DcritCoeff| + C, by positivity, min ε0 1, by positivity,
    fun ε hε hεε0 D hD => ?_⟩
  have hε1 : ε < 1 := lt_of_lt_of_le hεε0 (min_le_right _ _)
  obtain ⟨Hup, Hdn⟩ := H ε hε (lt_of_lt_of_le hεε0 (min_le_left _ _)) D hD
  have hZ : 0 < m.g.absSq := by unfold Network.absSq; positivity
  have hDl : 0 ≤ m.DlineAt ε := by
    have := pow_pos (abs_pos.mpr hE) 2; rw [sq_abs] at this
    unfold Model.DlineAt; positivity
  have h4 : C * ε ^ 4 ≤ C * ε ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le hε1.le (by norm_num)) hC.le
  have hc1 : m.DcritCoeff * ε ^ 2 ≤ |m.DcritCoeff| * ε ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg ε)
  have hc2 : -(|m.DcritCoeff| * ε ^ 2) ≤ m.DcritCoeff * ε ^ 2 := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le m.DcritCoeff) (sq_nonneg ε); linarith
  constructor
  · intro h
    refine Hup (le_trans (mul_le_mul_of_nonneg_left ?_ hDl) h)
    linarith
  · intro h
    refine Hdn (le_trans h (mul_le_mul_of_nonneg_left ?_ hDl))
    linarith

/-- The critical damping at scale `ε`: the infimum of the positive dampings whose model meets
the quartic Routh conditions (by `VSM.mem_den_locallyExponentiallyStable_iff` the boundary of
local exponential stability of a balanced physical model). -/
def Model.Dcrit (m : Model) (ε : ℝ) : ℝ := sInf {D : ℝ | 0 < D ∧ (m.atScale ε D).Routh}

/-- **`D_crit = D_line (1 + c₂ ε² + O(ε⁴))` as `ε = 1/ω₀ → 0⁺`** (`R, X` fixed, `L = ε X`): for
`E ≠ 0`, `R, X, M > 0` and `K > 0`,
`D_crit(ε)/D_line(ε) − 1 − c₂ ε² = O(ε⁴)` with the second-order coefficient
`c₂ = 2 (K/M)(1 − r²)/(1 + r²)²`, `r = R/X` (`VSM.Model.DcritCoeff`;
`VSM.Model.exists_routh_sandwich_two`). In particular the full model needs more damping than
`D_line` on a fast line with `R < X` and less with `R > X`. -/
@[tmio M, powerlib_domain] theorem Model.isBigO_Dcrit_sub (m : Model) (hE : m.g.E ≠ 0)
    (hR : 0 < m.g.R) (hX : 0 < m.g.X) (hM : 0 < m.g.M) (hK : 0 < m.K) :
    (fun ε => m.Dcrit ε / m.DlineAt ε - 1 - m.DcritCoeff * ε ^ 2) =O[𝓝[>] 0]
      (fun ε => ε ^ 4) := by
  obtain ⟨C, hC, ε0, hε0, H⟩ := m.exists_routh_sandwich_two hE hR hX hM hK
  set c := m.DcritCoeff with hc
  refine IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min ε0 (min 1 (1 / (|c| + C + 1))) by positivity)]
    with ε ⟨hε, hεε0⟩
  have hε1 : ε < 1 := lt_of_lt_of_le hεε0 ((min_le_right _ _).trans (min_le_left _ _))
  have hεc : ε < 1 / (|c| + C + 1) :=
    lt_of_lt_of_le hεε0 ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Hs⟩ : Nonempty (∀ D : ℝ, 0 < D →
      (m.DlineAt ε * (1 + c * ε ^ 2 + C * ε ^ 4) ≤ D → (m.atScale ε D).Routh) ∧
      (D ≤ m.DlineAt ε * (1 + c * ε ^ 2 - C * ε ^ 4) → (m.atScale ε D).RouthViolation)) :=
    ⟨H ε hε (lt_of_lt_of_le hεε0 (min_le_left _ _))⟩
  have hZ : 0 < m.g.absSq := by unfold Network.absSq; positivity
  have hDl : 0 < m.DlineAt ε := by
    have := pow_pos (abs_pos.mpr hE) 2; rw [sq_abs] at this
    unfold Model.DlineAt; positivity
  have hsmall : |c| * ε ^ 2 + C * ε ^ 4 < 1 := by
    have h := (lt_div_iff₀ (by positivity)).mp hεc
    have e2 : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε1.le (by norm_num)
    have e4 : ε ^ 4 ≤ ε := pow_le_of_le_one hε.le hε1.le (by norm_num)
    have : |c| * ε ^ 2 ≤ |c| * ε := mul_le_mul_of_nonneg_left e2 (abs_nonneg c)
    have : C * ε ^ 4 ≤ C * ε := mul_le_mul_of_nonneg_left e4 hC.le
    linarith
  have hc1 : -(|c| * ε ^ 2) ≤ c * ε ^ 2 := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le c) (sq_nonneg ε); linarith
  have hpos : 0 < m.DlineAt ε * (1 + c * ε ^ 2 + C * ε ^ 4) := by
    apply mul_pos hDl
    have : 0 ≤ C * ε ^ 4 := by positivity
    linarith
  have hup : m.DlineAt ε * (1 + c * ε ^ 2 + C * ε ^ 4) ∈
      {D : ℝ | 0 < D ∧ (m.atScale ε D).Routh} :=
    ⟨hpos, (Hs _ hpos).1 le_rfl⟩
  have hlow : ∀ D ∈ {D : ℝ | 0 < D ∧ (m.atScale ε D).Routh},
      m.DlineAt ε * (1 + c * ε ^ 2 - C * ε ^ 4) ≤ D := by
    rintro D ⟨hD, hr⟩
    by_contra h
    push Not at h
    have hv := (Hs D hD).2 h.le
    obtain ⟨h3, h1, h0, hg⟩ := hr
    have h2 := Criteria.quartic_routh_a2_pos h3 h1 h0 hg
    rcases hv with v | v | v | v | v <;> linarith
  have h1 : m.Dcrit ε ≤ m.DlineAt ε * (1 + c * ε ^ 2 + C * ε ^ 4) :=
    csInf_le ⟨0, fun D hD => hD.1.le⟩ hup
  have h2 : m.DlineAt ε * (1 + c * ε ^ 2 - C * ε ^ 4) ≤ m.Dcrit ε := le_csInf ⟨_, hup⟩ hlow
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ε ^ 4),
    abs_le]
  constructor
  · have : m.DlineAt ε * (1 + c * ε ^ 2 - C * ε ^ 4) / m.DlineAt ε ≤ m.Dcrit ε / m.DlineAt ε :=
      div_le_div_of_nonneg_right h2 hDl.le
    rw [mul_div_cancel_left₀ _ hDl.ne'] at this
    linarith
  · have : m.Dcrit ε / m.DlineAt ε ≤ m.DlineAt ε * (1 + c * ε ^ 2 + C * ε ^ 4) / m.DlineAt ε :=
      div_le_div_of_nonneg_right h1 hDl.le
    rw [mul_div_cancel_left₀ _ hDl.ne'] at this
    linarith

/-- **`D_crit = D_line (1 + O(ε²))` as `ε = 1/ω₀ → 0⁺`** (`R, X` fixed, `L = ε X`): for
`E ≠ 0`, `R, X, M > 0` and `K > 0`, `D_crit(ε)/D_line(ε) − 1 = O(ε²)` (the first-order form of
`VSM.Model.isBigO_Dcrit_sub`). -/
@[tmio M, powerlib_domain] theorem Model.isBigO_Dcrit (m : Model) (hE : m.g.E ≠ 0)
    (hR : 0 < m.g.R) (hX : 0 < m.g.X) (hM : 0 < m.g.M) (hK : 0 < m.K) :
    (fun ε => m.Dcrit ε / m.DlineAt ε - 1) =O[𝓝[>] 0] (fun ε => ε ^ 2) := by
  have h := m.isBigO_Dcrit_sub hE hR hX hM hK
  have h42 : (fun ε : ℝ => ε ^ 4) =O[𝓝[>] 0] (fun ε : ℝ => ε ^ 2) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε ⟨hε, hε1⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), one_mul]
    exact pow_le_pow_of_le_one hε.le hε1.le (by norm_num)
  have hc : (fun ε : ℝ => m.DcritCoeff * ε ^ 2) =O[𝓝[>] 0] (fun ε : ℝ => ε ^ 2) :=
    isBigO_const_mul_self _ _ _
  refine ((h.trans h42).add hc).congr_left fun ε => ?_
  ring

/-- **The full model's boundary is `D_line (1 + O(ε²))`.** For a balanced physical model with
`R > 0` and `K > 0` there are `C > 0` and `ε₀ > 0` such that on every line of time scale
`ε ∈ (0, ε₀)` (same reactance, power curve and set-point) the model with damping
`D ≥ D_line(ε)(1 + C ε²)` is locally exponentially stable and the model with positive damping
`D ≤ D_line(ε)(1 − C ε²)` is unstable. (Its quasi-static swing reduction is stable for every
`D > 0`, `Synchronous.Swing.mem_den_locallyExponentiallyStable`; that is not part of this
statement.) -/
@[tmio TM, powerlib_domain] theorem Model.atScale_mem_den_sandwich (m : Model)
    (hp : Meets m .physical) (hb : Meets m .balanced) (hR : 0 < m.g.R) (hK : 0 < m.K) :
    connection% (∃ C : ℝ, 0 < C ∧ ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 → ∀ D : ℝ, 0 < D →
      (m.DlineAt ε * (1 + C * ε ^ 2) ≤ D →
        m.atScale ε D ∈ family.den (.flow .locallyExponentiallyStable)) ∧
      (D ≤ m.DlineAt ε * (1 - C * ε ^ 2) → m.atScale ε D ∈ family.den (.flow .unstable))) := by
  unfold TMIO.Statement
  obtain ⟨hN, hM, -⟩ := hp
  have hX := hN.X_pos
  have hZ := hN.absSq_pos
  obtain ⟨C, hC, ε0, hε0, H⟩ := m.exists_routh_sandwich hN.E.ne' hR hX hM hK
  refine ⟨C, hC, ε0, hε0, fun ε hε hεε0 D hD => ?_⟩
  have hp' : Meets (m.atScale ε D) .physical :=
    ⟨⟨hN.E, hN.V, hN.R, mul_pos hε hX, one_div_pos.mpr hε⟩, hM, hD⟩
  have hb' : Meets (m.atScale ε D) .balanced := by
    change (m.atScale ε D).g.qssPower (m.atScale ε D).δ = m.g.Pref
    rw [FastLine.atScale_qssPower m D hε.ne' hZ]; exact hb
  obtain ⟨Hup, Hdn⟩ := H ε hε hεε0 D hD
  exact ⟨fun h => mem_den_locallyExponentiallyStable _ hp' hb' (Hup h),
    fun h => mem_den_unstable _ hp' hb' (Hdn h)⟩

end VSM

end powerlib.GFM.Line
